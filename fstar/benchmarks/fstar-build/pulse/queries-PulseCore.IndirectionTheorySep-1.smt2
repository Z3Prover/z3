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

(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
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
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.min (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun PulseCore.BaseHeapSig.disjoint_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.IndirectionTheorySep.disjoint_hogs (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.disjoint_mem (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.fresh_addr (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.hogs_bounded (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.hogs_ok (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.hogs_val () Term)
(declare-fun PulseCore.IndirectionTheorySep.hogs_val_compat (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.hogs_val_ok (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_ok (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop () Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop_ok (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.star_ (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star_@tok () Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.Inv (Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Inv_@_0 (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Inv_@x (Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.None (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.None_@x (Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.Pred (Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Pred_@_0 (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Pred_@x (Term) Term)
(declare-fun PulseCore.KnotInstantiation.address () Term)
(declare-fun PulseCore.KnotInstantiation.approx (Term) Term)
(declare-fun PulseCore.KnotInstantiation.approx@tok () Term)
(declare-fun PulseCore.KnotInstantiation.current_loc_ (Term) Term)
(declare-fun PulseCore.KnotInstantiation.hogs_val () Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.hogs_val_ (Term) Term)
; token
(declare-fun PulseCore.KnotInstantiation.hogs_val_@tok () Term)
(declare-fun PulseCore.KnotInstantiation.level_ (Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_hogs_val (Term Term Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.mem_pred () Term)
(declare-fun PulseCore.KnotInstantiation.premem () Term)
(declare-fun PulseCore.KnotInstantiation.read (Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.read@tok () Term)
(declare-fun PulseCore.KnotInstantiation.timeless_heap_of (Term) Term)
(declare-fun PulseCore.KnotInstantiation.uu___is_None (Term Term) Term)
(declare-fun PulseCore.MemoryAlt.mem (Universe) Term)
(declare-fun Tm_abs_489879e33d44f3d4936acefa7efa4b56 () Term)
(declare-fun Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b (Term Term) Term)
(declare-fun Tm_abs_4e2db54b5109d5649e7022159228c533 (Term) Term)
(declare-fun Tm_abs_55ac05e9fd9f69695861b020c2506c3e (Term Term) Term)
(declare-fun Tm_abs_92aa71317b69126d996c767868b3de21 () Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_debf9580a73a8e4a5e4175284a9b1868 (Term) Term)
; i: address -> Prims.GTot prop
(declare-fun Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48 () Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: premem -> Type0
(declare-fun Tm_arrow_71d208da69e8cfea945dbf406ab689bd () Term)
; n: FStar.Ghost.erased Prims.nat   -> FStar.FunctionalExtensionality.restricted_t mem_pred (fun _ -> mem_pred)
(declare-fun Tm_arrow_7ac6f1454590e311e0a1859016011947 () Term)
; _: mem_pred -> Type
(declare-fun Tm_arrow_7fe2824489cdd36821e86c7f738c6372 () Term)
; p1: mem_pred -> p2: mem_pred -> mem_pred
(declare-fun Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4 () Term)
; p: slprop -> q: slprop -> slprop
(declare-fun Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1 () Term)
; m: premem -> a: address -> hogs_val
(declare-fun Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235 () Term)
; _: x -> y
(declare-fun Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d (Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_564f0f80ca0d40f0690f15ce0035ab45 () Term)
(declare-fun Tm_refine_7b079aec204a306b131c0098fd4913a1 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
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
(define-fun is-PulseCore.KnotInstantiation.Inv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Inv
    (PulseCore.KnotInstantiation.Inv_@x __@x0)
    (PulseCore.KnotInstantiation.Inv_@_0 __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 108)
  (= __@x0 (PulseCore.KnotInstantiation.None (PulseCore.KnotInstantiation.None_@x __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.Pred ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 118)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Pred
    (PulseCore.KnotInstantiation.Pred_@x __@x0)
    (PulseCore.KnotInstantiation.Pred_@_0 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.unpack; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.read@tok))
  :named @kick_partial_app_0e61fc0bc8a5d5db6ef000948263af87))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star__elim; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.star_@tok))
  :named @kick_partial_app_2515dc4dec766504437675bff85de4e3))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star_elim; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.star@tok))
  :named @kick_partial_app_84c4af0df15e876c9ac5c75e0cdd3305))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx_def; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.approx@tok))
  :named @kick_partial_app_95e061ccbb60c1fa4755f79de1583f5d))
; interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
; interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3))
     (and
      ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3)))
    :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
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
; interpretation_Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_le'; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(53,25-53,32); use=PulseCore.IndirectionTheorySep.fst(35,10-35,11)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(53,25-53,32); use=PulseCore.IndirectionTheorySep.fst(35,10-35,11)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.address)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48))
; interpretation_Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(277,18-277,38); use=PulseCore.IndirectionTheorySep.fst(277,18-277,38)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(277,18-277,38); use=PulseCore.IndirectionTheorySep.fst(277,18-277,38)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.KnotInstantiation.mem_pred)
          (HasType @x2 PulseCore.KnotInstantiation.mem_pred))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) PulseCore.KnotInstantiation.mem_pred))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheorySep.fst(277,18-277,38); use=PulseCore.IndirectionTheorySep.fst(277,18-277,38)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.KnotInstantiation.mem_pred) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4))
; interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fst(335,4-335,8)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fst(335,4-335,8)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
          (HasType @x2 PulseCore.IndirectionTheorySep.slprop))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) PulseCore.IndirectionTheorySep.slprop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fst(335,4-335,8)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.IndirectionTheorySep.slprop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
; interpretation_Tm_arrow_71d208da69e8cfea945dbf406ab689bd
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(49,26-49,32); use=PulseCore.KnotInstantiation.fsti(49,26-49,36)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_71d208da69e8cfea945dbf406ab689bd)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(49,26-49,32); use=PulseCore.KnotInstantiation.fsti(49,26-49,36)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.premem)
         (HasType (ApplyTT @x0 @x1) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_71d208da69e8cfea945dbf406ab689bd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_71d208da69e8cfea945dbf406ab689bd))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_71d208da69e8cfea945dbf406ab689bd))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_71d208da69e8cfea945dbf406ab689bd))
; interpretation_Tm_arrow_7ac6f1454590e311e0a1859016011947
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(59,15-59,25); use=PulseCore.KnotInstantiation.fsti(59,15-59,42)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7ac6f1454590e311e0a1859016011947)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(59,15-59,25); use=PulseCore.KnotInstantiation.fsti(59,15-59,42)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat))
         (HasType
          (ApplyTT @x0 @x1)
          (FStar.FunctionalExtensionality.restricted_t
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.KnotInstantiation.mem_pred
           Tm_abs_92aa71317b69126d996c767868b3de21)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ac6f1454590e311e0a1859016011947.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_7ac6f1454590e311e0a1859016011947))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ac6f1454590e311e0a1859016011947))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ac6f1454590e311e0a1859016011947))
; interpretation_Tm_arrow_7fe2824489cdd36821e86c7f738c6372
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(59,30-59,38); use=PulseCore.KnotInstantiation.fsti(59,30-59,42)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7fe2824489cdd36821e86c7f738c6372)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(59,30-59,38); use=PulseCore.KnotInstantiation.fsti(59,30-59,42)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.mem_pred)
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7fe2824489cdd36821e86c7f738c6372.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_7fe2824489cdd36821e86c7f738c6372))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7fe2824489cdd36821e86c7f738c6372))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_7fe2824489cdd36821e86c7f738c6372))
; interpretation_Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235
;;; Fact-ids: Name PulseCore.KnotInstantiation.read; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(53,13-53,44); use=PulseCore.KnotInstantiation.fsti(53,13-53,44)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(53,13-53,44); use=PulseCore.KnotInstantiation.fsti(53,13-53,44)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.KnotInstantiation.premem)
          (HasType @x2 PulseCore.KnotInstantiation.address))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) PulseCore.KnotInstantiation.hogs_val))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235.1))
      (IsTotFun @x0)
      ;; def=PulseCore.KnotInstantiation.fsti(53,13-53,44); use=PulseCore.KnotInstantiation.fsti(53,13-53,44)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.KnotInstantiation.premem) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235))
; interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2))
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x2))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 113 (Term_constr_id (PulseCore.KnotInstantiation.Inv @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Inv))
  :named constructor_distinct_PulseCore.KnotInstantiation.Inv))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term))
   (! (= 108 (Term_constr_id (PulseCore.KnotInstantiation.None @x0)))
    :pattern ((PulseCore.KnotInstantiation.None @x0))
    :qid constructor_distinct_PulseCore.KnotInstantiation.None))
  :named constructor_distinct_PulseCore.KnotInstantiation.None))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 118 (Term_constr_id (PulseCore.KnotInstantiation.Pred @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Pred))
  :named constructor_distinct_PulseCore.KnotInstantiation.Pred))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@x0 Term))
   (! (= 101 (Term_constr_id (PulseCore.KnotInstantiation.hogs_val_ @x0)))
    :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
    :qid constructor_distinct_PulseCore.KnotInstantiation.hogs_val_))
  :named constructor_distinct_PulseCore.KnotInstantiation.hogs_val_))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid data_elim_PulseCore.KnotInstantiation.Inv))
  :named data_elim_PulseCore.KnotInstantiation.Inv))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.None @x1)
      (PulseCore.KnotInstantiation.hogs_val_ @x2))
     (HasTypeFuel @u0 @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.None @x1)
       (PulseCore.KnotInstantiation.hogs_val_ @x2)))
    :qid data_elim_PulseCore.KnotInstantiation.None))
  :named data_elim_PulseCore.KnotInstantiation.None))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid data_elim_PulseCore.KnotInstantiation.Pred))
  :named data_elim_PulseCore.KnotInstantiation.Pred))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x1))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Inv@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Inv@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.None @x1)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.None @x1)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.None@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.None@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x1))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Pred@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Pred@tok))
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.FunctionalExtensionality.feq))
  :named defn_equation_FStar.FunctionalExtensionality.feq))
; Equation for PulseCore.IndirectionTheorySep.disjoint_hogs
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_hogs; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(156,4-156,17); use=PulseCore.IndirectionTheorySep.fst(156,4-156,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1)
     (Prims.l_and
      (Prims.eq2
       U_zero
       Prims.nat
       (PulseCore.KnotInstantiation.level_ @x0)
       (PulseCore.KnotInstantiation.level_ @x1))
      (Prims.l_Forall
       U_zero
       PulseCore.KnotInstantiation.address
       (Tm_abs_55ac05e9fd9f69695861b020c2506c3e @x0 @x1))))
    :pattern ((PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1))
    :qid defn_equation_PulseCore.IndirectionTheorySep.disjoint_hogs))
  :named defn_equation_PulseCore.IndirectionTheorySep.disjoint_hogs))
; Equation for PulseCore.IndirectionTheorySep.disjoint_mem
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(192,4-192,16); use=PulseCore.IndirectionTheorySep.fst(192,4-192,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.disjoint_mem @x0 @x1)
     (Prims.l_and
      (Prims.l_and
       (PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1)
       (Prims.eq2
        U_zero
        Pulse.Lib.Loc.loc_id
        (PulseCore.KnotInstantiation.current_loc_ @x0)
        (PulseCore.KnotInstantiation.current_loc_ @x1)))
      (PulseCore.BaseHeapSig.disjoint_mem
       (U_succ (U_succ (U_succ U_zero)))
       (PulseCore.KnotInstantiation.timeless_heap_of @x0)
       (PulseCore.KnotInstantiation.timeless_heap_of @x1))))
    :pattern ((PulseCore.IndirectionTheorySep.disjoint_mem @x0 @x1))
    :qid defn_equation_PulseCore.IndirectionTheorySep.disjoint_mem))
  :named defn_equation_PulseCore.IndirectionTheorySep.disjoint_mem))
; Equation for PulseCore.IndirectionTheorySep.fresh_addr
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.fresh_addr; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(65,4-65,14); use=PulseCore.IndirectionTheorySep.fst(65,4-65,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.fresh_addr @x0 @x1)
     (Prims.l_Forall
      U_zero
      PulseCore.KnotInstantiation.address
      (Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b @x1 @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.fresh_addr @x0 @x1))
    :qid defn_equation_PulseCore.IndirectionTheorySep.fresh_addr))
  :named defn_equation_PulseCore.IndirectionTheorySep.fresh_addr))
; Equation for PulseCore.IndirectionTheorySep.hogs_bounded
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_bounded; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(68,4-68,16); use=PulseCore.IndirectionTheorySep.fst(68,4-68,16)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.hogs_bounded @x0)
     (Prims.l_Exists
      U_zero
      PulseCore.KnotInstantiation.address
      (Tm_abs_4e2db54b5109d5649e7022159228c533 @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_bounded @x0))
    :qid defn_equation_PulseCore.IndirectionTheorySep.hogs_bounded))
  :named defn_equation_PulseCore.IndirectionTheorySep.hogs_bounded))
; Equation for PulseCore.IndirectionTheorySep.hogs_ok
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(77,4-77,11); use=PulseCore.IndirectionTheorySep.fst(77,4-77,11)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.hogs_ok @x0)
     (Prims.l_and
      (PulseCore.IndirectionTheorySep.hogs_bounded @x0)
      (Prims.l_Forall
       U_zero
       PulseCore.KnotInstantiation.address
       (Tm_abs_debf9580a73a8e4a5e4175284a9b1868 @x0))))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_ok @x0))
    :qid defn_equation_PulseCore.IndirectionTheorySep.hogs_ok))
  :named defn_equation_PulseCore.IndirectionTheorySep.hogs_ok))
; Discriminator equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.uu___is_None; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.uu___is_None @x0 @x1)
     (BoxBool (is-PulseCore.KnotInstantiation.None @x1)))
    :pattern ((PulseCore.KnotInstantiation.uu___is_None @x0 @x1))
    :qid disc_equation_PulseCore.KnotInstantiation.None))
  :named disc_equation_PulseCore.KnotInstantiation.None))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid equation_FStar.FunctionalExtensionality.feq.1)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.FunctionalExtensionality.feq))
  :named equation_FStar.FunctionalExtensionality.feq))
; Equation for FStar.FunctionalExtensionality.is_restricted
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4)
     (Prims.eq2
      (U_max @u1 @u0)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      @x4))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.is_restricted))
  :named equation_FStar.FunctionalExtensionality.is_restricted))
; Equation for FStar.FunctionalExtensionality.restricted_t
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid equation_FStar.FunctionalExtensionality.restricted_t))
  :named equation_FStar.FunctionalExtensionality.restricted_t))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for PulseCore.BaseHeapSig.disjoint_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.disjoint_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,4-13,16); use=PulseCore.BaseHeapSig.fsti(13,4-13,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2) (PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.disjoint_mem))
  :named equation_PulseCore.BaseHeapSig.disjoint_mem))
; Equation for PulseCore.BaseHeapSig.mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.mem @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid equation_PulseCore.BaseHeapSig.mem))
  :named equation_PulseCore.BaseHeapSig.mem))
; Equation for PulseCore.IndirectionTheorySep.disjoint_hogs
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_hogs; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(156,4-156,17); use=PulseCore.IndirectionTheorySep.fst(156,4-156,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1))
     ;; def=PulseCore.IndirectionTheorySep.fst(157,2-158,55); use=PulseCore.IndirectionTheorySep.fst(157,2-158,55)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(157,2-157,26); use=PulseCore.IndirectionTheorySep.fst(157,2-157,26)
      (= (PulseCore.KnotInstantiation.level_ @x0) (PulseCore.KnotInstantiation.level_ @x1))
      ;; def=PulseCore.IndirectionTheorySep.fst(158,2-158,55); use=PulseCore.IndirectionTheorySep.fst(158,2-158,55)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.KnotInstantiation.address)
         ;; def=PulseCore.IndirectionTheorySep.fst(158,13-158,54); use=PulseCore.IndirectionTheorySep.fst(158,13-158,54)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(158,13-158,54); use=PulseCore.IndirectionTheorySep.fst(158,13-158,54)
          (PulseCore.IndirectionTheorySep.hogs_val_compat
           (PulseCore.KnotInstantiation.read @x0 @x2)
           (PulseCore.KnotInstantiation.read @x1 @x2))))
        :qid equation_PulseCore.IndirectionTheorySep.disjoint_hogs.1))))
    :pattern ((PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.disjoint_hogs))
  :named equation_PulseCore.IndirectionTheorySep.disjoint_hogs))
; Equation for PulseCore.IndirectionTheorySep.disjoint_mem
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(192,4-192,16); use=PulseCore.IndirectionTheorySep.fst(192,4-192,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.disjoint_mem @x0 @x1))
     ;; def=PulseCore.IndirectionTheorySep.fst(194,2-196,60); use=PulseCore.IndirectionTheorySep.fst(194,2-196,60)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(194,2-194,21); use=PulseCore.IndirectionTheorySep.fst(194,2-194,21)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(194,2-194,21); use=PulseCore.IndirectionTheorySep.fst(194,2-194,21)
       (PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1))
      ;; def=PulseCore.IndirectionTheorySep.fst(195,2-195,36); use=PulseCore.IndirectionTheorySep.fst(195,2-195,36)
      (=
       (PulseCore.KnotInstantiation.current_loc_ @x0)
       (PulseCore.KnotInstantiation.current_loc_ @x1))
      ;; def=PulseCore.IndirectionTheorySep.fst(196,2-196,60); use=PulseCore.IndirectionTheorySep.fst(196,2-196,60)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(196,2-196,60); use=PulseCore.IndirectionTheorySep.fst(196,2-196,60)
       (PulseCore.BaseHeapSig.disjoint_mem
        (U_succ (U_succ (U_succ U_zero)))
        (PulseCore.KnotInstantiation.timeless_heap_of @x0)
        (PulseCore.KnotInstantiation.timeless_heap_of @x1)))))
    :pattern ((PulseCore.IndirectionTheorySep.disjoint_mem @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.disjoint_mem))
  :named equation_PulseCore.IndirectionTheorySep.disjoint_mem))
; Equation for PulseCore.IndirectionTheorySep.fresh_addr
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.fresh_addr; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(65,4-65,14); use=PulseCore.IndirectionTheorySep.fst(65,4-65,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.fresh_addr @x0 @x1))
     ;; def=PulseCore.IndirectionTheorySep.fst(66,2-66,50); use=PulseCore.IndirectionTheorySep.fst(66,2-66,50)
     (forall ((@x2 Term))
      (! (implies
        (and
         (HasType @x2 PulseCore.KnotInstantiation.address)
         ;; def=PulseCore.IndirectionTheorySep.fst(66,23-66,29); use=PulseCore.IndirectionTheorySep.fst(66,23-66,29)
         (>=
          (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x2))
          (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x1))))
        ;; def=PulseCore.IndirectionTheorySep.fst(66,34-66,50); use=PulseCore.IndirectionTheorySep.fst(66,34-66,50)
        (BoxBool_proj_0
         (PulseCore.KnotInstantiation.uu___is_None
          PulseCore.KnotInstantiation.mem_pred
          (PulseCore.KnotInstantiation.read @x0 @x2))))
       :qid equation_PulseCore.IndirectionTheorySep.fresh_addr.1)))
    :pattern ((PulseCore.IndirectionTheorySep.fresh_addr @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.fresh_addr))
  :named equation_PulseCore.IndirectionTheorySep.fresh_addr))
; Equation for PulseCore.IndirectionTheorySep.hogs_bounded
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_bounded; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(68,4-68,16); use=PulseCore.IndirectionTheorySep.fst(68,4-68,16)
  (forall ((@x0 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.hogs_bounded @x0))
     ;; def=PulseCore.IndirectionTheorySep.fst(69,2-69,26); use=PulseCore.IndirectionTheorySep.fst(69,2-69,26)
     (exists ((@x1 Term))
      (! (and
        (HasType @x1 PulseCore.KnotInstantiation.address)
        ;; def=PulseCore.IndirectionTheorySep.fst(69,12-69,26); use=PulseCore.IndirectionTheorySep.fst(69,12-69,26)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(69,12-69,26); use=PulseCore.IndirectionTheorySep.fst(69,12-69,26)
         (PulseCore.IndirectionTheorySep.fresh_addr @x0 @x1)))
       :qid equation_PulseCore.IndirectionTheorySep.hogs_bounded.1)))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_bounded @x0))
    :qid equation_PulseCore.IndirectionTheorySep.hogs_bounded))
  :named equation_PulseCore.IndirectionTheorySep.hogs_bounded))
; Equation for PulseCore.IndirectionTheorySep.hogs_ok
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(77,4-77,11); use=PulseCore.IndirectionTheorySep.fst(77,4-77,11)
  (forall ((@x0 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.hogs_ok @x0))
     ;; def=PulseCore.IndirectionTheorySep.fst(78,2-79,34); use=PulseCore.IndirectionTheorySep.fst(78,2-79,34)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(78,2-78,16); use=PulseCore.IndirectionTheorySep.fst(78,2-78,16)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(78,2-78,16); use=PulseCore.IndirectionTheorySep.fst(78,2-78,16)
       (PulseCore.IndirectionTheorySep.hogs_bounded @x0))
      ;; def=PulseCore.IndirectionTheorySep.fst(79,2-79,34); use=PulseCore.IndirectionTheorySep.fst(79,2-79,34)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.address)
         ;; def=PulseCore.IndirectionTheorySep.fst(79,12-79,34); use=PulseCore.IndirectionTheorySep.fst(79,12-79,34)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(79,12-79,34); use=PulseCore.IndirectionTheorySep.fst(79,12-79,34)
          (PulseCore.IndirectionTheorySep.hogs_val_ok (PulseCore.KnotInstantiation.read @x0 @x1))))
        :qid equation_PulseCore.IndirectionTheorySep.hogs_ok.1))))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_ok @x0))
    :qid equation_PulseCore.IndirectionTheorySep.hogs_ok))
  :named equation_PulseCore.IndirectionTheorySep.hogs_ok))
; Equation for PulseCore.IndirectionTheorySep.hogs_val
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_val; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (=
   PulseCore.IndirectionTheorySep.hogs_val
   (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred))
  :named equation_PulseCore.IndirectionTheorySep.hogs_val))
; Equation for PulseCore.IndirectionTheorySep.hogs_val_compat
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_val_compat; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(149,4-149,19); use=PulseCore.IndirectionTheorySep.fst(149,4-149,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.hogs_val_compat @x0 @x1)
     (let
       ((@lb2
         (FStar.Pervasives.Native.Mktuple2
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred)
          (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred)
          @x0
          @x1)))
      (ite
       (is-PulseCore.KnotInstantiation.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
       Prims.l_True
       (ite
        (is-PulseCore.KnotInstantiation.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))
        Prims.l_True
        (ite
         (and
          (is-PulseCore.KnotInstantiation.Pred (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
          (is-PulseCore.KnotInstantiation.Pred (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
         (Prims.eq2
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.KnotInstantiation.mem_pred
          (PulseCore.KnotInstantiation.Pred_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
          (PulseCore.KnotInstantiation.Pred_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
         (ite
          (and
           (is-PulseCore.KnotInstantiation.Inv (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
           (is-PulseCore.KnotInstantiation.Inv (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
          (Prims.eq2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.KnotInstantiation.mem_pred
           (PulseCore.KnotInstantiation.Inv_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
           (PulseCore.KnotInstantiation.Inv_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
          (ite
           (and
            (is-PulseCore.KnotInstantiation.Inv (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
            (is-PulseCore.KnotInstantiation.Pred (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
           Prims.l_False
           (ite
            (and
             (is-PulseCore.KnotInstantiation.Pred (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
             (is-PulseCore.KnotInstantiation.Inv (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
            Prims.l_False
            Tm_unit))))))))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_val_compat @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.hogs_val_compat))
  :named equation_PulseCore.IndirectionTheorySep.hogs_val_compat))
; Equation for PulseCore.IndirectionTheorySep.hogs_val_ok
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_val_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(71,4-71,15); use=PulseCore.IndirectionTheorySep.fst(71,4-71,15)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.hogs_val_ok @x0)
     (let ((@lb1 @x0))
      (ite
       (is-PulseCore.KnotInstantiation.None @lb1)
       Prims.l_True
       (ite
        (is-PulseCore.KnotInstantiation.Pred @lb1)
        (PulseCore.IndirectionTheorySep.slprop_ok (PulseCore.KnotInstantiation.Pred_@_0 @lb1))
        (ite
         (is-PulseCore.KnotInstantiation.Inv @lb1)
         (PulseCore.IndirectionTheorySep.slprop_ok (PulseCore.KnotInstantiation.Inv_@_0 @lb1))
         Tm_unit)))))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_val_ok @x0))
    :qid equation_PulseCore.IndirectionTheorySep.hogs_val_ok))
  :named equation_PulseCore.IndirectionTheorySep.hogs_val_ok))
; Equation for PulseCore.IndirectionTheorySep.mem
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (= PulseCore.IndirectionTheorySep.mem Tm_refine_564f0f80ca0d40f0690f15ce0035ab45)
  :named equation_PulseCore.IndirectionTheorySep.mem))
; Equation for PulseCore.IndirectionTheorySep.mem_ok
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(81,4-81,10); use=PulseCore.IndirectionTheorySep.fst(81,4-81,10)
  (forall ((@x0 Term))
   (! (= (PulseCore.IndirectionTheorySep.mem_ok @x0) (PulseCore.IndirectionTheorySep.hogs_ok @x0))
    :pattern ((PulseCore.IndirectionTheorySep.mem_ok @x0))
    :qid equation_PulseCore.IndirectionTheorySep.mem_ok))
  :named equation_PulseCore.IndirectionTheorySep.mem_ok))
; Equation for PulseCore.IndirectionTheorySep.slprop
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (= PulseCore.IndirectionTheorySep.slprop Tm_refine_7b079aec204a306b131c0098fd4913a1)
  :named equation_PulseCore.IndirectionTheorySep.slprop))
; Equation for PulseCore.IndirectionTheorySep.star
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(335,4-335,8); use=PulseCore.IndirectionTheorySep.fst(335,4-335,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.star @x0 @x1)
     (PulseCore.IndirectionTheorySep.star_ @x0 @x1))
    :pattern ((PulseCore.IndirectionTheorySep.star @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.star))
  :named equation_PulseCore.IndirectionTheorySep.star))
; Equation for PulseCore.KnotInstantiation.address
;;; Fact-ids: Name PulseCore.KnotInstantiation.address; Namespace PulseCore.KnotInstantiation
(assert
 (! (= PulseCore.KnotInstantiation.address (FStar.Ghost.erased U_zero Prims.nat))
  :named equation_PulseCore.KnotInstantiation.address))
; Equation for PulseCore.KnotInstantiation.hogs_val
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! (=
   PulseCore.KnotInstantiation.hogs_val
   (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred))
  :named equation_PulseCore.KnotInstantiation.hogs_val))
; Equation for PulseCore.KnotInstantiation.map_hogs_val
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,4-38,16); use=PulseCore.KnotInstantiation.fsti(38,4-38,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.map_hogs_val @x0 @x1 @x2 @x3)
     (let ((@lb4 @x3))
      (ite
       (is-PulseCore.KnotInstantiation.None @lb4)
       (PulseCore.KnotInstantiation.None @x1)
       (ite
        (is-PulseCore.KnotInstantiation.Pred @lb4)
        (PulseCore.KnotInstantiation.Pred
         @x1
         (ApplyTT @x2 (PulseCore.KnotInstantiation.Pred_@_0 @lb4)))
        (ite
         (is-PulseCore.KnotInstantiation.Inv @lb4)
         (PulseCore.KnotInstantiation.Inv
          @x1
          (ApplyTT @x2 (PulseCore.KnotInstantiation.Inv_@_0 @lb4)))
         Tm_unit)))))
    :pattern ((PulseCore.KnotInstantiation.map_hogs_val @x0 @x1 @x2 @x3))
    :qid equation_PulseCore.KnotInstantiation.map_hogs_val))
  :named equation_PulseCore.KnotInstantiation.map_hogs_val))
; Equation for PulseCore.KnotInstantiation.mem_pred
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (=
   PulseCore.KnotInstantiation.mem_pred
   (FStar.FunctionalExtensionality.restricted_t
    (U_succ (U_succ (U_succ (U_succ U_zero))))
    U_zero
    PulseCore.KnotInstantiation.premem
    Tm_abs_489879e33d44f3d4936acefa7efa4b56))
  :named equation_PulseCore.KnotInstantiation.mem_pred))
; Equation for PulseCore.MemoryAlt.mem
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.mem @u0) (PulseCore.BaseHeapSig.mem (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid equation_PulseCore.MemoryAlt.mem))
  :named equation_PulseCore.MemoryAlt.mem))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (= 102 (Term_constr_id PulseCore.KnotInstantiation.hogs_val_@tok))
  :named fresh_token_PulseCore.KnotInstantiation.hogs_val_@tok))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (PulseCore.KnotInstantiation.hogs_val_ @x2))
     (or
      (and
       (is-PulseCore.KnotInstantiation.None @x1)
       (= @x2 (PulseCore.KnotInstantiation.None_@x @x1)))
      (and (is-PulseCore.KnotInstantiation.Inv @x1) (= @x2 (PulseCore.KnotInstantiation.Inv_@x @x1)))
      (and
       (is-PulseCore.KnotInstantiation.Pred @x1)
       (= @x2 (PulseCore.KnotInstantiation.Pred_@x @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (PulseCore.KnotInstantiation.hogs_val_ @x2)))
    :qid fuel_guarded_inversion_PulseCore.KnotInstantiation.hogs_val_))
  :named fuel_guarded_inversion_PulseCore.KnotInstantiation.hogs_val_))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.mem))
  :named function_token_typing_PulseCore.BaseHeapSig.mem))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid function_token_typing_PulseCore.Heap2.heap))
  :named function_token_typing_PulseCore.Heap2.heap))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_val; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.hogs_val
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.hogs_val))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.mem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.mem))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(335,4-335,8); use=PulseCore.IndirectionTheorySep.fst(335,4-335,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.IndirectionTheorySep.star@tok Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
     ;; def=PulseCore.IndirectionTheorySep.fst(335,4-335,8); use=PulseCore.IndirectionTheorySep.fst(335,4-335,8)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x1) @x2)
        (PulseCore.IndirectionTheorySep.star @x1 @x2))
       :pattern ((PulseCore.IndirectionTheorySep.star @x1 @x2))
       :qid function_token_typing_PulseCore.IndirectionTheorySep.star.1)))
    :pattern ((ApplyTT @x0 PulseCore.IndirectionTheorySep.star@tok))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.star))
  :named function_token_typing_PulseCore.IndirectionTheorySep.star))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(277,4-277,9); use=PulseCore.IndirectionTheorySep.fst(277,4-277,9)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.IndirectionTheorySep.star_@tok Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4))
     ;; def=PulseCore.IndirectionTheorySep.fst(277,4-277,9); use=PulseCore.IndirectionTheorySep.fst(277,4-277,9)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star_@tok @x1) @x2)
        (PulseCore.IndirectionTheorySep.star_ @x1 @x2))
       :pattern ((PulseCore.IndirectionTheorySep.star_ @x1 @x2))
       :qid function_token_typing_PulseCore.IndirectionTheorySep.star_.1)))
    :pattern ((ApplyTT @x0 PulseCore.IndirectionTheorySep.star_@tok))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.star_))
  :named function_token_typing_PulseCore.IndirectionTheorySep.star_))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.address; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType PulseCore.KnotInstantiation.address (Tm_type U_zero))
  :named function_token_typing_PulseCore.KnotInstantiation.address))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(59,4-59,10); use=PulseCore.KnotInstantiation.fsti(59,4-59,10)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.KnotInstantiation.approx@tok Tm_arrow_7ac6f1454590e311e0a1859016011947))
     ;; def=PulseCore.KnotInstantiation.fsti(59,4-59,10); use=PulseCore.KnotInstantiation.fsti(59,4-59,10)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT PulseCore.KnotInstantiation.approx@tok @x1)
        (PulseCore.KnotInstantiation.approx @x1))
       :pattern ((PulseCore.KnotInstantiation.approx @x1))
       :qid function_token_typing_PulseCore.KnotInstantiation.approx.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.approx@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.approx))
  :named function_token_typing_PulseCore.KnotInstantiation.approx))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.hogs_val
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.KnotInstantiation.hogs_val))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.mem_pred
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.KnotInstantiation.mem_pred))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType PulseCore.KnotInstantiation.premem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.KnotInstantiation.premem))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.read; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(53,4-53,8); use=PulseCore.KnotInstantiation.fsti(53,4-53,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.KnotInstantiation.read@tok Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235))
     ;; def=PulseCore.KnotInstantiation.fsti(53,4-53,8); use=PulseCore.KnotInstantiation.fsti(53,4-53,8)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT PulseCore.KnotInstantiation.read@tok @x1) @x2)
        (PulseCore.KnotInstantiation.read @x1 @x2))
       :pattern ((PulseCore.KnotInstantiation.read @x1 @x2))
       :qid function_token_typing_PulseCore.KnotInstantiation.read.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.read@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.read))
  :named function_token_typing_PulseCore.KnotInstantiation.read))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.mem))
  :named function_token_typing_PulseCore.MemoryAlt.mem))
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
; haseq for Tm_refine_564f0f80ca0d40f0690f15ce0035ab45
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_564f0f80ca0d40f0690f15ce0035ab45))
   (Valid
    (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.KnotInstantiation.premem)))
  :named haseqTm_refine_564f0f80ca0d40f0690f15ce0035ab45))
; haseq for Tm_refine_7b079aec204a306b131c0098fd4913a1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_7b079aec204a306b131c0098fd4913a1))
   (Valid
    (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.KnotInstantiation.mem_pred)))
  :named haseqTm_refine_7b079aec204a306b131c0098fd4913a1))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_a94de11175d00fdbbdf07b37c09f231c
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
; interpretation_Tm_abs_489879e33d44f3d4936acefa7efa4b56
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fsti(49,33-49,36)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_489879e33d44f3d4936acefa7efa4b56 @x0) Prims.prop)
    :pattern ((ApplyTT Tm_abs_489879e33d44f3d4936acefa7efa4b56 @x0))
    :qid interpretation_Tm_abs_489879e33d44f3d4936acefa7efa4b56))
  :named interpretation_Tm_abs_489879e33d44f3d4936acefa7efa4b56))
; interpretation_Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.fresh_addr; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(66,2-66,50); use=PulseCore.IndirectionTheorySep.fst(66,2-66,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_GreaterThanOrEqual
        (FStar.Ghost.reveal U_zero Prims.nat @x0)
        (FStar.Ghost.reveal U_zero Prims.nat @x1)))
      (Prims.b2t
       (PulseCore.KnotInstantiation.uu___is_None
        PulseCore.KnotInstantiation.mem_pred
        (PulseCore.KnotInstantiation.read @x2 @x0)))))
    :pattern ((ApplyTT (Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b @x1 @x2) @x0))
    :qid interpretation_Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b))
  :named interpretation_Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b))
; interpretation_Tm_abs_4e2db54b5109d5649e7022159228c533
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_bounded; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(69,2-69,26); use=PulseCore.IndirectionTheorySep.fst(69,2-69,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_4e2db54b5109d5649e7022159228c533 @x1) @x0)
     (PulseCore.IndirectionTheorySep.fresh_addr @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_4e2db54b5109d5649e7022159228c533 @x1) @x0))
    :qid interpretation_Tm_abs_4e2db54b5109d5649e7022159228c533))
  :named interpretation_Tm_abs_4e2db54b5109d5649e7022159228c533))
; interpretation_Tm_abs_55ac05e9fd9f69695861b020c2506c3e
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_hogs; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(158,2-158,55); use=PulseCore.IndirectionTheorySep.fst(158,2-158,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_55ac05e9fd9f69695861b020c2506c3e @x1 @x2) @x0)
     (PulseCore.IndirectionTheorySep.hogs_val_compat
      (PulseCore.KnotInstantiation.read @x1 @x0)
      (PulseCore.KnotInstantiation.read @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_55ac05e9fd9f69695861b020c2506c3e @x1 @x2) @x0))
    :qid interpretation_Tm_abs_55ac05e9fd9f69695861b020c2506c3e))
  :named interpretation_Tm_abs_55ac05e9fd9f69695861b020c2506c3e))
; interpretation_Tm_abs_92aa71317b69126d996c767868b3de21
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fsti(59,39-59,42)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_92aa71317b69126d996c767868b3de21 @x0) PulseCore.KnotInstantiation.mem_pred)
    :pattern ((ApplyTT Tm_abs_92aa71317b69126d996c767868b3de21 @x0))
    :qid interpretation_Tm_abs_92aa71317b69126d996c767868b3de21))
  :named interpretation_Tm_abs_92aa71317b69126d996c767868b3de21))
; interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 (ApplyTT @x4 @x0) (ApplyTT @x5 @x0) (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; interpretation_Tm_abs_debf9580a73a8e4a5e4175284a9b1868
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(79,2-79,34); use=PulseCore.IndirectionTheorySep.fst(79,2-79,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_debf9580a73a8e4a5e4175284a9b1868 @x1) @x0)
     (PulseCore.IndirectionTheorySep.hogs_val_ok (PulseCore.KnotInstantiation.read @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_debf9580a73a8e4a5e4175284a9b1868 @x1) @x0))
    :qid interpretation_Tm_abs_debf9580a73a8e4a5e4175284a9b1868))
  :named interpretation_Tm_abs_debf9580a73a8e4a5e4175284a9b1868))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (and
   (IsTotFun PulseCore.KnotInstantiation.hogs_val_@tok)
   ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType
       (PulseCore.KnotInstantiation.hogs_val_ @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
     :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
     :qid kinding_PulseCore.KnotInstantiation.hogs_val_@tok)))
  :named kinding_PulseCore.KnotInstantiation.hogs_val_@tok))
; kinding_Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_le'; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48 (Tm_type U_zero))
  :named kinding_Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48))
; kinding_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
; kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
     (Tm_type (U_max @u2 (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
       (Tm_type (U_max @u2 (U_succ @u1)))))
    :qid kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; kinding_Tm_arrow_71d208da69e8cfea945dbf406ab689bd
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_71d208da69e8cfea945dbf406ab689bd
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_71d208da69e8cfea945dbf406ab689bd))
; kinding_Tm_arrow_7ac6f1454590e311e0a1859016011947
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_7ac6f1454590e311e0a1859016011947
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_7ac6f1454590e311e0a1859016011947))
; kinding_Tm_arrow_7fe2824489cdd36821e86c7f738c6372
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_7fe2824489cdd36821e86c7f738c6372
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_7fe2824489cdd36821e86c7f738c6372))
; kinding_Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_a773be1ac26aba19ed7b9f6bda94c9d4))
; kinding_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
; kinding_Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235
;;; Fact-ids: Name PulseCore.KnotInstantiation.read; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_dba4f4a0c3fe1d5a36e24332cb40a235))
; kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.fresh_addr; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(66,2-66,50); use=PulseCore.IndirectionTheorySep.fst(66,2-66,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       PulseCore.KnotInstantiation.address
       (Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b @x0 @x1)))
     ;; def=PulseCore.IndirectionTheorySep.fst(66,2-66,50); use=PulseCore.IndirectionTheorySep.fst(66,2-66,50)
     (forall ((@x2 Term))
      (! (implies
        (and
         (HasType @x2 PulseCore.KnotInstantiation.address)
         ;; def=PulseCore.IndirectionTheorySep.fst(66,23-66,29); use=PulseCore.IndirectionTheorySep.fst(66,23-66,29)
         (>=
          (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x2))
          (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x0))))
        ;; def=PulseCore.IndirectionTheorySep.fst(66,34-66,50); use=PulseCore.IndirectionTheorySep.fst(66,34-66,50)
        (BoxBool_proj_0
         (PulseCore.KnotInstantiation.uu___is_None
          PulseCore.KnotInstantiation.mem_pred
          (PulseCore.KnotInstantiation.read @x1 @x2))))
       :qid l_quant_interp_1aaa30063b333a036003d52eef53b364.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        PulseCore.KnotInstantiation.address
        (Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b @x0 @x1))))
    :qid l_quant_interp_1aaa30063b333a036003d52eef53b364))
  :named l_quant_interp_1aaa30063b333a036003d52eef53b364))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_hogs; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(158,2-158,55); use=PulseCore.IndirectionTheorySep.fst(158,2-158,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       PulseCore.KnotInstantiation.address
       (Tm_abs_55ac05e9fd9f69695861b020c2506c3e @x0 @x1)))
     ;; def=PulseCore.IndirectionTheorySep.fst(158,2-158,55); use=PulseCore.IndirectionTheorySep.fst(158,2-158,55)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 PulseCore.KnotInstantiation.address)
        ;; def=PulseCore.IndirectionTheorySep.fst(158,13-158,54); use=PulseCore.IndirectionTheorySep.fst(158,13-158,54)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(158,13-158,54); use=PulseCore.IndirectionTheorySep.fst(158,13-158,54)
         (PulseCore.IndirectionTheorySep.hogs_val_compat
          (PulseCore.KnotInstantiation.read @x0 @x2)
          (PulseCore.KnotInstantiation.read @x1 @x2))))
       :qid l_quant_interp_3f3d4ebf8426b15dcea9b96b0137d3c2.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        PulseCore.KnotInstantiation.address
        (Tm_abs_55ac05e9fd9f69695861b020c2506c3e @x0 @x1))))
    :qid l_quant_interp_3f3d4ebf8426b15dcea9b96b0137d3c2))
  :named l_quant_interp_3f3d4ebf8426b15dcea9b96b0137d3c2))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_bounded; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(69,2-69,26); use=PulseCore.IndirectionTheorySep.fst(69,2-69,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       PulseCore.KnotInstantiation.address
       (Tm_abs_4e2db54b5109d5649e7022159228c533 @x0)))
     ;; def=PulseCore.IndirectionTheorySep.fst(69,2-69,26); use=PulseCore.IndirectionTheorySep.fst(69,2-69,26)
     (exists ((@x1 Term))
      (! (and
        (HasType @x1 PulseCore.KnotInstantiation.address)
        ;; def=PulseCore.IndirectionTheorySep.fst(69,12-69,26); use=PulseCore.IndirectionTheorySep.fst(69,12-69,26)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(69,12-69,26); use=PulseCore.IndirectionTheorySep.fst(69,12-69,26)
         (PulseCore.IndirectionTheorySep.fresh_addr @x0 @x1)))
       :qid l_quant_interp_acc2813de95a673a317e8af021ffba1e.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        PulseCore.KnotInstantiation.address
        (Tm_abs_4e2db54b5109d5649e7022159228c533 @x0))))
    :qid l_quant_interp_acc2813de95a673a317e8af021ffba1e))
  :named l_quant_interp_acc2813de95a673a317e8af021ffba1e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5)))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
  :named l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(79,2-79,34); use=PulseCore.IndirectionTheorySep.fst(79,2-79,34)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       PulseCore.KnotInstantiation.address
       (Tm_abs_debf9580a73a8e4a5e4175284a9b1868 @x0)))
     ;; def=PulseCore.IndirectionTheorySep.fst(79,2-79,34); use=PulseCore.IndirectionTheorySep.fst(79,2-79,34)
     (forall ((@x1 Term))
      (! (implies
        (HasType @x1 PulseCore.KnotInstantiation.address)
        ;; def=PulseCore.IndirectionTheorySep.fst(79,12-79,34); use=PulseCore.IndirectionTheorySep.fst(79,12-79,34)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(79,12-79,34); use=PulseCore.IndirectionTheorySep.fst(79,12-79,34)
         (PulseCore.IndirectionTheorySep.hogs_val_ok (PulseCore.KnotInstantiation.read @x0 @x1))))
       :qid l_quant_interp_c42fff96f1a1c982a52ce69d183a8883.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        PulseCore.KnotInstantiation.address
        (Tm_abs_debf9580a73a8e4a5e4175284a9b1868 @x0))))
    :qid l_quant_interp_c42fff96f1a1c982a52ce69d183a8883))
  :named l_quant_interp_c42fff96f1a1c982a52ce69d183a8883))
; Lemma: FStar.FunctionalExtensionality.extensionality
;;; Fact-ids: Name FStar.FunctionalExtensionality.extensionality; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=FStar.FunctionalExtensionality.fsti(133,21-133,72)
     (iff
      ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
       (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
      ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=FStar.FunctionalExtensionality.fsti(133,41-133,71)
      (=
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x5))))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.FunctionalExtensionality.extensionality))
  :named lemma_FStar.FunctionalExtensionality.extensionality))
; Lemma: FStar.FunctionalExtensionality.feq_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
     (Valid
      ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
      (FStar.FunctionalExtensionality.feq
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       @x4)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid lemma_FStar.FunctionalExtensionality.feq_on_domain))
  :named lemma_FStar.FunctionalExtensionality.feq_on_domain))
; Lemma: FStar.FunctionalExtensionality.idempotence_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.idempotence_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(84,12-84,58); use=FStar.FunctionalExtensionality.fsti(84,12-84,58)
     (=
      (FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :pattern
     ((FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :qid lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
  :named lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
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
; Lemma: PulseCore.Heap2.disjoint_sym
;;; Fact-ids: Name PulseCore.Heap2.disjoint_sym; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.heap @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     ;; def=PulseCore.Heap2.fsti(79,10-79,46); use=PulseCore.Heap2.fsti(79,10-79,46)
     (iff
      ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.Heap2.fsti(79,11-79,25)
      (Valid
       ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.Heap2.fsti(79,11-79,25)
       (PulseCore.Heap2.disjoint @u0 @x1 @x2))
      ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.Heap2.fsti(79,31-79,45)
      (Valid
       ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.Heap2.fsti(79,31-79,45)
       (PulseCore.Heap2.disjoint @u0 @x2 @x1))))
    :pattern ((PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap2.disjoint_sym))
  :named lemma_PulseCore.Heap2.disjoint_sym))
; Lemma: PulseCore.IndirectionTheorySep.approx_approx
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.approx_approx; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x2 PulseCore.KnotInstantiation.mem_pred))
     ;; def=PulseCore.IndirectionTheorySep.fst(30,58-30,103); use=PulseCore.IndirectionTheorySep.fst(30,58-30,103)
     (=
      (ApplyTT
       (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0)
       (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x1) @x2))
      (ApplyTT
       (ApplyTT
        PulseCore.KnotInstantiation.approx@tok
        (FStar.Ghost.hide
         U_zero
         Prims.nat
         (Prims.min
          (FStar.Ghost.reveal U_zero Prims.nat @x0)
          (FStar.Ghost.reveal U_zero Prims.nat @x1))))
       @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0)
       (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x1) @x2)))
    :qid lemma_PulseCore.IndirectionTheorySep.approx_approx))
  :named lemma_PulseCore.IndirectionTheorySep.approx_approx))
; Lemma: PulseCore.IndirectionTheorySep.disjoint_hogs_read
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_hogs_read; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.premem)
      (HasType @x2 PulseCore.KnotInstantiation.address)
      ;; def=PulseCore.IndirectionTheorySep.fst(161,20-161,41); use=PulseCore.IndirectionTheorySep.fst(161,20-161,41)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(161,20-161,41); use=PulseCore.IndirectionTheorySep.fst(161,20-161,41)
       (PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1)))
     ;; def=PulseCore.IndirectionTheorySep.fst(162,15-162,56); use=PulseCore.IndirectionTheorySep.fst(162,15-162,56)
     (Valid
      ;; def=PulseCore.IndirectionTheorySep.fst(162,15-162,56); use=PulseCore.IndirectionTheorySep.fst(162,15-162,56)
      (PulseCore.IndirectionTheorySep.hogs_val_compat
       (PulseCore.KnotInstantiation.read @x0 @x2)
       (PulseCore.KnotInstantiation.read @x1 @x2))))
    :pattern
     ((PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1)
      (PulseCore.KnotInstantiation.read @x0 @x2))
    :pattern
     ((PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1)
      (PulseCore.KnotInstantiation.read @x1 @x2))
    :qid lemma_PulseCore.IndirectionTheorySep.disjoint_hogs_read))
  :named lemma_PulseCore.IndirectionTheorySep.disjoint_hogs_read))
; Lemma: PulseCore.KnotInstantiation.approx_def
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx_def; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.mem_pred)
      (HasType @x2 PulseCore.KnotInstantiation.premem))
     ;; def=PulseCore.KnotInstantiation.fsti(61,10-61,66); use=PulseCore.KnotInstantiation.fsti(61,10-61,66)
     (=
      (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0) @x1) @x2)
      (let
        ((@lb3
          (Prims.op_GreaterThanOrEqual
           (PulseCore.KnotInstantiation.level_ @x2)
           (FStar.Ghost.reveal U_zero Prims.nat @x0))))
       (ite (= @lb3 (BoxBool true)) Prims.l_False (ApplyTT @x1 @x2)))))
    :pattern ((ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0) @x1) @x2))
    :qid lemma_PulseCore.KnotInstantiation.approx_def))
  :named lemma_PulseCore.KnotInstantiation.approx_def))
; Lemma: PulseCore.KnotInstantiation.approx_read
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx_read; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.address))
     ;; def=PulseCore.KnotInstantiation.fsti(95,10-95,67); use=PulseCore.KnotInstantiation.fsti(95,10-95,67)
     (=
      (PulseCore.KnotInstantiation.map_hogs_val
       PulseCore.KnotInstantiation.mem_pred
       PulseCore.KnotInstantiation.mem_pred
       (PulseCore.KnotInstantiation.approx
        (FStar.Ghost.hide U_zero Prims.nat (PulseCore.KnotInstantiation.level_ @x0)))
       (PulseCore.KnotInstantiation.read @x0 @x1))
      (PulseCore.KnotInstantiation.read @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.read @x0 @x1))
    :qid lemma_PulseCore.KnotInstantiation.approx_read))
  :named lemma_PulseCore.KnotInstantiation.approx_read))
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
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Inv_@_0 (PulseCore.KnotInstantiation.Inv @x0 @x1)) @x1)
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Inv_@_0))
  :named projection_inverse_PulseCore.KnotInstantiation.Inv_@_0))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Inv_@x (PulseCore.KnotInstantiation.Inv @x0 @x1)) @x0)
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Inv_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.Inv_@x))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term))
   (! (= (PulseCore.KnotInstantiation.None_@x (PulseCore.KnotInstantiation.None @x0)) @x0)
    :pattern ((PulseCore.KnotInstantiation.None @x0))
    :qid projection_inverse_PulseCore.KnotInstantiation.None_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.None_@x))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Pred_@_0 (PulseCore.KnotInstantiation.Pred @x0 @x1)) @x1)
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Pred_@_0))
  :named projection_inverse_PulseCore.KnotInstantiation.Pred_@_0))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Pred_@x (PulseCore.KnotInstantiation.Pred @x0 @x1)) @x0)
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Pred_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.Pred_@x))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(84,10-84,31); use=PulseCore.IndirectionTheorySep.fst(84,10-84,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_564f0f80ca0d40f0690f15ce0035ab45)
     (and
      (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem)
      ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(84,21-84,29)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(84,21-84,29)
       (PulseCore.IndirectionTheorySep.mem_ok @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_564f0f80ca0d40f0690f15ce0035ab45))
    :qid refinement_interpretation_Tm_refine_564f0f80ca0d40f0690f15ce0035ab45))
  :named refinement_interpretation_Tm_refine_564f0f80ca0d40f0690f15ce0035ab45))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(107,13-107,39); use=PulseCore.IndirectionTheorySep.fst(107,13-107,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7b079aec204a306b131c0098fd4913a1)
     (and
      (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.mem_pred)
      ;; def=PulseCore.IndirectionTheorySep.fst(107,26-107,37); use=PulseCore.IndirectionTheorySep.fst(107,26-107,37)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(107,26-107,37); use=PulseCore.IndirectionTheorySep.fst(107,26-107,37)
       (PulseCore.IndirectionTheorySep.slprop_ok @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7b079aec204a306b131c0098fd4913a1))
    :qid refinement_interpretation_Tm_refine_7b079aec204a306b131c0098fd4913a1))
  :named refinement_interpretation_Tm_refine_7b079aec204a306b131c0098fd4913a1))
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
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x4 @x5 @u2 @u3))
      ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
       (FStar.FunctionalExtensionality.is_restricted @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_refine_564f0f80ca0d40f0690f15ce0035ab45
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_564f0f80ca0d40f0690f15ce0035ab45))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_refine_7b079aec204a306b131c0098fd4913a1
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_7b079aec204a306b131c0098fd4913a1))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x2
       (PulseCore.KnotInstantiation.Inv @x1 @x2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Inv))
  :named subterm_ordering_PulseCore.KnotInstantiation.Inv))
; subterm ordering
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x2
       (PulseCore.KnotInstantiation.Pred @x1 @x2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Pred))
  :named subterm_ordering_PulseCore.KnotInstantiation.Pred))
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
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(335,4-335,8); use=PulseCore.IndirectionTheorySep.fst(335,4-335,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0) @x1)
     (PulseCore.IndirectionTheorySep.star @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0) @x1))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.star))
  :named token_correspondence_PulseCore.IndirectionTheorySep.star))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(277,4-277,9); use=PulseCore.IndirectionTheorySep.fst(277,4-277,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star_@tok @x0) @x1)
     (PulseCore.IndirectionTheorySep.star_ @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star_@tok @x0) @x1))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.star_))
  :named token_correspondence_PulseCore.IndirectionTheorySep.star_))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(59,4-59,10); use=PulseCore.KnotInstantiation.fsti(59,4-59,10)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0)
     (PulseCore.KnotInstantiation.approx @x0))
    :pattern ((ApplyTT PulseCore.KnotInstantiation.approx@tok @x0))
    :qid token_correspondence_PulseCore.KnotInstantiation.approx))
  :named token_correspondence_PulseCore.KnotInstantiation.approx))
; name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.KnotInstantiation.hogs_val_@tok @x0)
     (PulseCore.KnotInstantiation.hogs_val_ @x0))
    :pattern ((ApplyTT PulseCore.KnotInstantiation.hogs_val_@tok @x0))
    :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
    :qid token_correspondence_PulseCore.KnotInstantiation.hogs_val_@tok))
  :named token_correspondence_PulseCore.KnotInstantiation.hogs_val_@tok))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.read; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(53,4-53,8); use=PulseCore.KnotInstantiation.fsti(53,4-53,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.KnotInstantiation.read@tok @x0) @x1)
     (PulseCore.KnotInstantiation.read @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.KnotInstantiation.read@tok @x0) @x1))
    :qid token_correspondence_PulseCore.KnotInstantiation.read))
  :named token_correspondence_PulseCore.KnotInstantiation.read))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.FunctionalExtensionality.feq))
  :named typing_FStar.FunctionalExtensionality.feq))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.is_restricted))
  :named typing_FStar.FunctionalExtensionality.is_restricted))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(74,4-74,13); use=FStar.FunctionalExtensionality.fsti(74,4-74,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.on_domain))
  :named typing_FStar.FunctionalExtensionality.on_domain))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
     (HasType
      (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid typing_FStar.FunctionalExtensionality.restricted_t))
  :named typing_FStar.FunctionalExtensionality.restricted_t))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.disjoint_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,4-13,16); use=PulseCore.BaseHeapSig.fsti(13,4-13,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.BaseHeapSig.mem @u0))
      (HasType @x2 (PulseCore.BaseHeapSig.mem @u0)))
     (HasType (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2))
    :qid typing_PulseCore.BaseHeapSig.disjoint_mem))
  :named typing_PulseCore.BaseHeapSig.disjoint_mem))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid typing_PulseCore.BaseHeapSig.mem))
  :named typing_PulseCore.BaseHeapSig.mem))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.disjoint; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(75,4-75,12); use=PulseCore.Heap2.fsti(75,4-75,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.heap @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     (HasType (PulseCore.Heap2.disjoint @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.disjoint))
  :named typing_PulseCore.Heap2.disjoint))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid typing_PulseCore.Heap2.heap))
  :named typing_PulseCore.Heap2.heap))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_hogs; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(156,4-156,17); use=PulseCore.IndirectionTheorySep.fst(156,4-156,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.premem))
     (HasType (PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.disjoint_hogs @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.disjoint_hogs))
  :named typing_PulseCore.IndirectionTheorySep.disjoint_hogs))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(192,4-192,16); use=PulseCore.IndirectionTheorySep.fst(192,4-192,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.premem))
     (HasType (PulseCore.IndirectionTheorySep.disjoint_mem @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.disjoint_mem @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.disjoint_mem))
  :named typing_PulseCore.IndirectionTheorySep.disjoint_mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.fresh_addr; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(65,4-65,14); use=PulseCore.IndirectionTheorySep.fst(65,4-65,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.address))
     (HasType (PulseCore.IndirectionTheorySep.fresh_addr @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.fresh_addr @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.fresh_addr))
  :named typing_PulseCore.IndirectionTheorySep.fresh_addr))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_bounded; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(68,4-68,16); use=PulseCore.IndirectionTheorySep.fst(68,4-68,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.IndirectionTheorySep.hogs_bounded @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_bounded @x0))
    :qid typing_PulseCore.IndirectionTheorySep.hogs_bounded))
  :named typing_PulseCore.IndirectionTheorySep.hogs_bounded))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(77,4-77,11); use=PulseCore.IndirectionTheorySep.fst(77,4-77,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.IndirectionTheorySep.hogs_ok @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_ok @x0))
    :qid typing_PulseCore.IndirectionTheorySep.hogs_ok))
  :named typing_PulseCore.IndirectionTheorySep.hogs_ok))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_val; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.hogs_val
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.hogs_val))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_val_compat; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(149,4-149,19); use=PulseCore.IndirectionTheorySep.fst(149,4-149,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.hogs_val)
      (HasType @x1 PulseCore.IndirectionTheorySep.hogs_val))
     (HasType (PulseCore.IndirectionTheorySep.hogs_val_compat @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_val_compat @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.hogs_val_compat))
  :named typing_PulseCore.IndirectionTheorySep.hogs_val_compat))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_val_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(71,4-71,15); use=PulseCore.IndirectionTheorySep.fst(71,4-71,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.hogs_val)
     (HasType (PulseCore.IndirectionTheorySep.hogs_val_ok @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_val_ok @x0))
    :qid typing_PulseCore.IndirectionTheorySep.hogs_val_ok))
  :named typing_PulseCore.IndirectionTheorySep.hogs_val_ok))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.mem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(81,4-81,10); use=PulseCore.IndirectionTheorySep.fst(81,4-81,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.IndirectionTheorySep.mem_ok @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.mem_ok @x0))
    :qid typing_PulseCore.IndirectionTheorySep.mem_ok))
  :named typing_PulseCore.IndirectionTheorySep.mem_ok))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(61,24-61,33); use=PulseCore.IndirectionTheorySep.fst(61,24-61,33)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.mem_pred)
     (HasType (PulseCore.IndirectionTheorySep.slprop_ok @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.slprop_ok @x0))
    :qid typing_PulseCore.IndirectionTheorySep.slprop_ok))
  :named typing_PulseCore.IndirectionTheorySep.slprop_ok))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(335,4-335,8); use=PulseCore.IndirectionTheorySep.fst(335,4-335,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.IndirectionTheorySep.star @x0 @x1) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.star @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.star))
  :named typing_PulseCore.IndirectionTheorySep.star))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(277,4-277,9); use=PulseCore.IndirectionTheorySep.fst(277,4-277,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.mem_pred)
      (HasType @x1 PulseCore.KnotInstantiation.mem_pred))
     (HasType (PulseCore.IndirectionTheorySep.star_ @x0 @x1) PulseCore.KnotInstantiation.mem_pred))
    :pattern ((PulseCore.IndirectionTheorySep.star_ @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.star_))
  :named typing_PulseCore.IndirectionTheorySep.star_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.address; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType PulseCore.KnotInstantiation.address (Tm_type U_zero))
  :named typing_PulseCore.KnotInstantiation.address))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(59,4-59,10); use=PulseCore.KnotInstantiation.fsti(59,4-59,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
     (HasType
      (PulseCore.KnotInstantiation.approx @x0)
      (FStar.FunctionalExtensionality.restricted_t
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       PulseCore.KnotInstantiation.mem_pred
       Tm_abs_92aa71317b69126d996c767868b3de21)))
    :pattern ((PulseCore.KnotInstantiation.approx @x0))
    :qid typing_PulseCore.KnotInstantiation.approx))
  :named typing_PulseCore.KnotInstantiation.approx))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.current_loc_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(56,4-56,16); use=PulseCore.KnotInstantiation.fsti(56,4-56,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.current_loc_ @x0) Pulse.Lib.Loc.loc_id))
    :pattern ((PulseCore.KnotInstantiation.current_loc_ @x0))
    :qid typing_PulseCore.KnotInstantiation.current_loc_))
  :named typing_PulseCore.KnotInstantiation.current_loc_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.hogs_val
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.KnotInstantiation.hogs_val))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.level_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(54,4-54,10); use=PulseCore.KnotInstantiation.fsti(54,4-54,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.level_ @x0) Prims.nat))
    :pattern ((PulseCore.KnotInstantiation.level_ @x0))
    :qid typing_PulseCore.KnotInstantiation.level_))
  :named typing_PulseCore.KnotInstantiation.level_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,4-38,16); use=PulseCore.KnotInstantiation.fsti(38,4-38,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x2 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1))
      (HasType @x3 (PulseCore.KnotInstantiation.hogs_val_ @x0)))
     (HasType
      (PulseCore.KnotInstantiation.map_hogs_val @x0 @x1 @x2 @x3)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern ((PulseCore.KnotInstantiation.map_hogs_val @x0 @x1 @x2 @x3))
    :qid typing_PulseCore.KnotInstantiation.map_hogs_val))
  :named typing_PulseCore.KnotInstantiation.map_hogs_val))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.mem_pred
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.KnotInstantiation.mem_pred))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType PulseCore.KnotInstantiation.premem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.KnotInstantiation.premem))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.read; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(53,4-53,8); use=PulseCore.KnotInstantiation.fsti(53,4-53,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.address))
     (HasType (PulseCore.KnotInstantiation.read @x0 @x1) PulseCore.KnotInstantiation.hogs_val))
    :pattern ((PulseCore.KnotInstantiation.read @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.read))
  :named typing_PulseCore.KnotInstantiation.read))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.timeless_heap_of; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(57,4-57,20); use=PulseCore.KnotInstantiation.fsti(57,4-57,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.timeless_heap_of @x0) (PulseCore.MemoryAlt.mem U_zero)))
    :pattern ((PulseCore.KnotInstantiation.timeless_heap_of @x0))
    :qid typing_PulseCore.KnotInstantiation.timeless_heap_of))
  :named typing_PulseCore.KnotInstantiation.timeless_heap_of))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.uu___is_None; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.hogs_val_ @x0)))
     (HasType (PulseCore.KnotInstantiation.uu___is_None @x0 @x1) Prims.bool))
    :pattern ((PulseCore.KnotInstantiation.uu___is_None @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.uu___is_None))
  :named typing_PulseCore.KnotInstantiation.uu___is_None))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid typing_PulseCore.MemoryAlt.mem))
  :named typing_PulseCore.MemoryAlt.mem))
; typing_Tm_abs_489879e33d44f3d4936acefa7efa4b56
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType Tm_abs_489879e33d44f3d4936acefa7efa4b56 Tm_arrow_71d208da69e8cfea945dbf406ab689bd)
  :named typing_Tm_abs_489879e33d44f3d4936acefa7efa4b56))
; typing_Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.fresh_addr; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(66,2-66,50); use=PulseCore.IndirectionTheorySep.fst(66,2-66,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b @x0 @x1)
     Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48)
    :pattern ((Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b @x0 @x1))
    :qid typing_Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b))
  :named typing_Tm_abs_4d04b9aa49fc05fe75ef45afaf97ee5b))
; typing_Tm_abs_4e2db54b5109d5649e7022159228c533
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_bounded; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(69,2-69,26); use=PulseCore.IndirectionTheorySep.fst(69,2-69,26)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_4e2db54b5109d5649e7022159228c533 @x0)
     Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48)
    :pattern ((Tm_abs_4e2db54b5109d5649e7022159228c533 @x0))
    :qid typing_Tm_abs_4e2db54b5109d5649e7022159228c533))
  :named typing_Tm_abs_4e2db54b5109d5649e7022159228c533))
; typing_Tm_abs_55ac05e9fd9f69695861b020c2506c3e
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_hogs; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(158,2-158,55); use=PulseCore.IndirectionTheorySep.fst(158,2-158,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_55ac05e9fd9f69695861b020c2506c3e @x0 @x1)
     Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48)
    :pattern ((Tm_abs_55ac05e9fd9f69695861b020c2506c3e @x0 @x1))
    :qid typing_Tm_abs_55ac05e9fd9f69695861b020c2506c3e))
  :named typing_Tm_abs_55ac05e9fd9f69695861b020c2506c3e))
; typing_Tm_abs_92aa71317b69126d996c767868b3de21
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType Tm_abs_92aa71317b69126d996c767868b3de21 Tm_arrow_7fe2824489cdd36821e86c7f738c6372)
  :named typing_Tm_abs_92aa71317b69126d996c767868b3de21))
; typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; typing_Tm_abs_debf9580a73a8e4a5e4175284a9b1868
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(79,2-79,34); use=PulseCore.IndirectionTheorySep.fst(79,2-79,34)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_debf9580a73a8e4a5e4175284a9b1868 @x0)
     Tm_arrow_4f10c1d8f95bb3759bd2dba9c88e7b48)
    :pattern ((Tm_abs_debf9580a73a8e4a5e4175284a9b1868 @x0))
    :qid typing_Tm_abs_debf9580a73a8e4a5e4175284a9b1868))
  :named typing_Tm_abs_debf9580a73a8e4a5e4175284a9b1868))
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
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop)
;   (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (w': PulseCore.IndirectionTheorySep.mem & PulseCore.IndirectionTheorySep.mem)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2))
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.mem_ok w'._2)).
;   (* - Subtyping check failed\n  - Expected type\n      is1: PulseCore.KnotInstantiation.premem{disjoint_mem w'._1 is1}\n    got type mem *)
;   PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType
        @x3
        (FStar.Pervasives.Native.tuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         PulseCore.IndirectionTheorySep.mem))
       (HasType
        @x4
        (Prims.squash
         (PulseCore.IndirectionTheorySep.disjoint_mem
          (FStar.Pervasives.Native.__proj__Mktuple2__item___1
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x3)
          (FStar.Pervasives.Native.__proj__Mktuple2__item___2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x3))))
       (HasType
        @x5
        (Prims.squash
         (PulseCore.IndirectionTheorySep.mem_ok
          (FStar.Pervasives.Native.__proj__Mktuple2__item___2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x3)))))
      ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(368,78-368,83)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
        (PulseCore.IndirectionTheorySep.disjoint_mem
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          @x3)
         (FStar.Pervasives.Native.__proj__Mktuple2__item___2
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          @x3)))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))

(declare-fun Tm_refine_9ed2228983e30473fd1412494078707a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(84,21-367,53); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9ed2228983e30473fd1412494078707a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9ed2228983e30473fd1412494078707a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9ed2228983e30473fd1412494078707a))
  :named refinement_kinding_Tm_refine_9ed2228983e30473fd1412494078707a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(84,21-367,53); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ed2228983e30473fd1412494078707a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
       (PulseCore.IndirectionTheorySep.mem_ok @x2))
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x3) @x4) @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9ed2228983e30473fd1412494078707a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9ed2228983e30473fd1412494078707a))
  :named refinement_interpretation_Tm_refine_9ed2228983e30473fd1412494078707a))
; haseq for Tm_refine_9ed2228983e30473fd1412494078707a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(84,21-367,53); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9ed2228983e30473fd1412494078707a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9ed2228983e30473fd1412494078707a @x0 @x1 @x2))))
    :qid haseqTm_refine_9ed2228983e30473fd1412494078707a))
  :named haseqTm_refine_9ed2228983e30473fd1412494078707a))

; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop)
;   (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_:
;   Prims.squash (PulseCore.IndirectionTheorySep.mem_ok w /\
;       PulseCore.IndirectionTheorySep.star p1 p2 w)).
;   (* - Subtyping check failed\n  - Expected type w: PulseCore.KnotInstantiation.premem{star p1 p2 w}\n    got type w: mem{star p1 p2 w} *)
;   PulseCore.IndirectionTheorySep.star p1 p2 w
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_9ed2228983e30473fd1412494078707a @x2 @x0 @x1)))
      ;; def=PulseCore.IndirectionTheorySep.fst(360,43-360,55); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(360,43-360,55); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(360,43-360,55); use=PulseCore.IndirectionTheorySep.fst(369,31-369,32)
        (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0) @x1) @x2))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.join_mem (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.join_premem (Term Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.Mkpremem2 (Term Term Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem2_@current_loc (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem2_@hogs (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem2_@saved_credits (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok () Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap (Term) Term)
(declare-fun PulseCore.KnotInstantiation.credits_ (Term) Term)
(declare-fun PulseCore.KnotInstantiation.pack (Term Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.premem2 () Term)
(declare-fun Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52 (Term Term) Term)
(declare-fun Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c () Term)
; _: address -> Type
(declare-fun Tm_arrow_0901993f86a11194fb44afbdf232bc68 () Term)
; a: address -> hogs_val_ mem_pred
(declare-fun Tm_arrow_13b341e38a7af80f41935465e6f1c8e5 () Term)
; _: address -> hogs_val
(declare-fun Tm_arrow_166b970d33733d7c1c08dfc09e6ab729 () Term)
; projectee: premem2 -> _: address -> hogs_val
(declare-fun Tm_arrow_c047abefe23a70032795af5b2f744d14 () Term)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
(declare-fun Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 (Universe Term) Term)
(declare-fun Tm_refine_d07d538e734ba6879316547ab36fe134 (Term) Term)
(declare-fun Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 (Term Term Term) Term)
(declare-fun Tm_refine_f75e9821ae38e795e83d7c021c9ff31c (Universe Term) Term)
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.Mkpremem2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 197)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Mkpremem2
    (PulseCore.KnotInstantiation.Mkpremem2_@hogs __@x0)
    (PulseCore.KnotInstantiation.Mkpremem2_@saved_credits __@x0)
    (PulseCore.KnotInstantiation.Mkpremem2_@current_loc __@x0)
    (PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.read_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok))
  :named @kick_partial_app_25f1c5f51da9488902a7c5a2bbf887d2))
; interpretation_Tm_arrow_0901993f86a11194fb44afbdf232bc68
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(53,25-53,32); use=PulseCore.IndirectionTheorySep.fst(203,11-204,28)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0901993f86a11194fb44afbdf232bc68)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(53,25-53,32); use=PulseCore.IndirectionTheorySep.fst(203,11-204,28)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.address)
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_0901993f86a11194fb44afbdf232bc68.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_0901993f86a11194fb44afbdf232bc68))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_0901993f86a11194fb44afbdf232bc68))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_0901993f86a11194fb44afbdf232bc68))
; interpretation_Tm_arrow_13b341e38a7af80f41935465e6f1c8e5
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,15-53,32); use=PulseCore.IndirectionTheorySep.fst(203,11-203,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_13b341e38a7af80f41935465e6f1c8e5)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(28,15-53,32); use=PulseCore.IndirectionTheorySep.fst(203,11-203,13)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.address)
         (HasType
          (ApplyTT @x0 @x1)
          (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_13b341e38a7af80f41935465e6f1c8e5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_13b341e38a7af80f41935465e6f1c8e5))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_13b341e38a7af80f41935465e6f1c8e5))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_13b341e38a7af80f41935465e6f1c8e5))
; interpretation_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,8-65,27); use=PulseCore.KnotInstantiation.fsti(65,8-65,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_166b970d33733d7c1c08dfc09e6ab729)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(65,8-65,27); use=PulseCore.KnotInstantiation.fsti(65,8-65,27)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.address)
         (HasType (ApplyTT @x0 @x1) PulseCore.KnotInstantiation.hogs_val))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
; interpretation_Tm_arrow_c047abefe23a70032795af5b2f744d14
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-65,27); use=PulseCore.KnotInstantiation.fsti(64,10-65,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_c047abefe23a70032795af5b2f744d14)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(64,10-65,27); use=PulseCore.KnotInstantiation.fsti(64,10-65,27)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.premem2)
         (HasType (ApplyTT @x0 @x1) Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_c047abefe23a70032795af5b2f744d14.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_c047abefe23a70032795af5b2f744d14))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_c047abefe23a70032795af5b2f744d14))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_c047abefe23a70032795af5b2f744d14))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 197 (Term_constr_id (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3)))
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Mkpremem2))
  :named constructor_distinct_PulseCore.KnotInstantiation.Mkpremem2))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! (= 189 (Term_constr_id PulseCore.KnotInstantiation.premem2))
  :named constructor_distinct_PulseCore.KnotInstantiation.premem2))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
      PulseCore.KnotInstantiation.premem2)
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_166b970d33733d7c1c08dfc09e6ab729)
      (HasTypeFuel @u0 @x2 (FStar.Ghost.erased U_zero Prims.nat))
      (HasTypeFuel @u0 @x3 Pulse.Lib.Loc.loc_id)
      (HasTypeFuel @u0 @x4 (PulseCore.MemoryAlt.mem U_zero))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
       PulseCore.KnotInstantiation.premem2))
    :qid data_elim_PulseCore.KnotInstantiation.Mkpremem2))
  :named data_elim_PulseCore.KnotInstantiation.Mkpremem2))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_166b970d33733d7c1c08dfc09e6ab729)
      (HasTypeFuel @u0 @x2 (FStar.Ghost.erased U_zero Prims.nat))
      (HasTypeFuel @u0 @x3 Pulse.Lib.Loc.loc_id)
      (HasTypeFuel @u0 @x4 (PulseCore.MemoryAlt.mem U_zero)))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
      PulseCore.KnotInstantiation.premem2))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
       PulseCore.KnotInstantiation.premem2))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Mkpremem2@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Mkpremem2@tok))
; Equation for PulseCore.BaseHeapSig.join_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,4-15,12); use=PulseCore.BaseHeapSig.fsti(15,4-15,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2) (PulseCore.Heap2.join @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.join_mem))
  :named equation_PulseCore.BaseHeapSig.join_mem))
; Equation for PulseCore.IndirectionTheorySep.join_premem
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(198,4-198,15); use=PulseCore.IndirectionTheorySep.fst(198,4-198,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.join_premem @x0 @x1)
     (PulseCore.KnotInstantiation.pack
      (FStar.Ghost.hide U_zero Prims.nat (PulseCore.KnotInstantiation.level_ @x0))
      (PulseCore.KnotInstantiation.Mkpremem2
       (FStar.FunctionalExtensionality.on_domain
        U_zero
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.address
        Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c
        (Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52 @x0 @x1))
       (FStar.Ghost.hide
        U_zero
        Prims.nat
        (Prims.op_Addition
         (PulseCore.KnotInstantiation.credits_ @x0)
         (PulseCore.KnotInstantiation.credits_ @x1)))
       (PulseCore.KnotInstantiation.current_loc_ @x0)
       (PulseCore.BaseHeapSig.join_mem
        (U_succ (U_succ (U_succ U_zero)))
        (PulseCore.KnotInstantiation.timeless_heap_of @x0)
        (PulseCore.KnotInstantiation.timeless_heap_of @x1)))))
    :pattern ((PulseCore.IndirectionTheorySep.join_premem @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.join_premem))
  :named equation_PulseCore.IndirectionTheorySep.join_premem))
; inversion axiom
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem2)
     (is-PulseCore.KnotInstantiation.Mkpremem2 @x1))
    :pattern ((HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem2))
    :qid fuel_guarded_inversion_PulseCore.KnotInstantiation.premem2))
  :named fuel_guarded_inversion_PulseCore.KnotInstantiation.premem2))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok
       Tm_arrow_c047abefe23a70032795af5b2f744d14))
     ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x1)
        (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x1))
       :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x1))
       :qid function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
  :named function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_ext; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.KnotInstantiation.fsti(90,66-90,76)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_d07d538e734ba6879316547ab36fe134
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(198,29-198,66); use=PulseCore.IndirectionTheorySep.fst(198,29-198,66)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_d07d538e734ba6879316547ab36fe134 @x0)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.KnotInstantiation.premem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_d07d538e734ba6879316547ab36fe134 @x0))))
    :qid haseqTm_refine_d07d538e734ba6879316547ab36fe134))
  :named haseqTm_refine_d07d538e734ba6879316547ab36fe134))
; haseq for Tm_refine_e98c94b532d086ebf8d36c1fbea45c86
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star__elim; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(290,9-290,116); use=PulseCore.IndirectionTheorySep.fst(290,9-290,116)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (FStar.Pervasives.Native.tuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x0 @x1 @x2))))
    :qid haseqTm_refine_e98c94b532d086ebf8d36c1fbea45c86))
  :named haseqTm_refine_e98c94b532d086ebf8d36c1fbea45c86))
; interpretation_Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(204,6-207,36); use=PulseCore.IndirectionTheorySep.fst(204,6-207,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52 @x1 @x2) @x0)
     (let
       ((@lb3
         (FStar.Pervasives.Native.Mktuple2
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred)
          (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred)
          (PulseCore.KnotInstantiation.read @x1 @x0)
          (PulseCore.KnotInstantiation.read @x2 @x0))))
      (ite
       (and
        (is-PulseCore.KnotInstantiation.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
        (is-PulseCore.KnotInstantiation.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
       (PulseCore.KnotInstantiation.None PulseCore.KnotInstantiation.mem_pred)
       (ite
        (is-PulseCore.KnotInstantiation.Pred (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
        (PulseCore.KnotInstantiation.Pred
         PulseCore.KnotInstantiation.mem_pred
         (PulseCore.KnotInstantiation.Pred_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
        (ite
         (is-PulseCore.KnotInstantiation.Pred (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))
         (PulseCore.KnotInstantiation.Pred
          PulseCore.KnotInstantiation.mem_pred
          (PulseCore.KnotInstantiation.Pred_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
         (ite
          (is-PulseCore.KnotInstantiation.Inv (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
          (PulseCore.KnotInstantiation.Inv
           PulseCore.KnotInstantiation.mem_pred
           (PulseCore.KnotInstantiation.Inv_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
          (ite
           (is-PulseCore.KnotInstantiation.Inv (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))
           (PulseCore.KnotInstantiation.Inv
            PulseCore.KnotInstantiation.mem_pred
            (PulseCore.KnotInstantiation.Inv_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
           Tm_unit)))))))
    :pattern ((ApplyTT (Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52))
  :named interpretation_Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52))
; interpretation_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,11-123,12); use=PulseCore.IndirectionTheorySep.fst(203,11-203,13)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c @x0)
     (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred))
    :pattern ((ApplyTT Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c @x0))
    :qid interpretation_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c))
  :named interpretation_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c))
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.premem2
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_PulseCore.KnotInstantiation.premem2@tok))
; kinding_Tm_arrow_0901993f86a11194fb44afbdf232bc68
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_0901993f86a11194fb44afbdf232bc68
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_0901993f86a11194fb44afbdf232bc68))
; kinding_Tm_arrow_13b341e38a7af80f41935465e6f1c8e5
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_13b341e38a7af80f41935465e6f1c8e5
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_13b341e38a7af80f41935465e6f1c8e5))
; kinding_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_166b970d33733d7c1c08dfc09e6ab729
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
; kinding_Tm_arrow_c047abefe23a70032795af5b2f744d14
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_c047abefe23a70032795af5b2f744d14
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_c047abefe23a70032795af5b2f744d14))
; Lemma: PulseCore.KnotInstantiation.credits_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.credits_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     ;; def=PulseCore.KnotInstantiation.fsti(80,10-80,57); use=PulseCore.KnotInstantiation.fsti(80,10-80,57)
     (=
      (PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack @x0 @x1))
      (FStar.Ghost.reveal
       U_zero
       Prims.nat
       (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x1))))
    :pattern ((PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.credits_pack))
  :named lemma_PulseCore.KnotInstantiation.credits_pack))
; Lemma: PulseCore.KnotInstantiation.current_loc_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.current_loc_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     ;; def=PulseCore.KnotInstantiation.fsti(83,10-83,59); use=PulseCore.KnotInstantiation.fsti(83,10-83,59)
     (=
      (PulseCore.KnotInstantiation.current_loc_ (PulseCore.KnotInstantiation.pack @x0 @x1))
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x1)))
    :pattern ((PulseCore.KnotInstantiation.current_loc_ (PulseCore.KnotInstantiation.pack @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.current_loc_pack))
  :named lemma_PulseCore.KnotInstantiation.current_loc_pack))
; Lemma: PulseCore.KnotInstantiation.level_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.level_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     ;; def=PulseCore.KnotInstantiation.fsti(86,10-86,41); use=PulseCore.KnotInstantiation.fsti(86,10-86,41)
     (=
      (PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.pack @x0 @x1))
      (FStar.Ghost.reveal U_zero Prims.nat @x0)))
    :pattern ((PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.pack @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.level_pack))
  :named lemma_PulseCore.KnotInstantiation.level_pack))
; Lemma: PulseCore.KnotInstantiation.read_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.read_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2)
      (HasType @x2 PulseCore.KnotInstantiation.address))
     ;; def=PulseCore.KnotInstantiation.fsti(74,10-74,67); use=PulseCore.KnotInstantiation.fsti(74,10-74,67)
     (=
      (PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.pack @x0 @x1) @x2)
      (PulseCore.KnotInstantiation.map_hogs_val
       PulseCore.KnotInstantiation.mem_pred
       PulseCore.KnotInstantiation.mem_pred
       (PulseCore.KnotInstantiation.approx @x0)
       (ApplyTT (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x1) @x2))))
    :pattern ((PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.pack @x0 @x1) @x2))
    :qid lemma_PulseCore.KnotInstantiation.read_pack))
  :named lemma_PulseCore.KnotInstantiation.read_pack))
; Lemma: PulseCore.KnotInstantiation.timeless_heap_of_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.timeless_heap_of_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     ;; def=PulseCore.KnotInstantiation.fsti(77,10-77,58); use=PulseCore.KnotInstantiation.fsti(77,10-77,58)
     (=
      (PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.KnotInstantiation.pack @x0 @x1))
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x1)))
    :pattern
     ((PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.KnotInstantiation.pack @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.timeless_heap_of_pack))
  :named lemma_PulseCore.KnotInstantiation.timeless_heap_of_pack))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(67,2-67,13); use=PulseCore.KnotInstantiation.fsti(67,2-67,13)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0)
     (PulseCore.KnotInstantiation.Mkpremem2_@current_loc @x0))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@current_loc))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@current_loc))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0)
     (PulseCore.KnotInstantiation.Mkpremem2_@hogs @x0))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@hogs))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@hogs))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(66,2-66,15); use=PulseCore.KnotInstantiation.fsti(66,2-66,15)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0)
     (PulseCore.KnotInstantiation.Mkpremem2_@saved_credits @x0))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@saved_credits))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@saved_credits))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(68,2-68,15); use=PulseCore.KnotInstantiation.fsti(68,2-68,15)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0)
     (PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap @x0))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem2_@current_loc
      (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@current_loc))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@current_loc))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem2_@hogs
      (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@hogs))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@hogs))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem2_@saved_credits
      (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@saved_credits))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@saved_credits))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap
      (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_ext; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.KnotInstantiation.fsti(90,66-90,76)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.KnotInstantiation.fsti(90,66-90,76)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,22-15,53); use=PulseCore.BaseHeapSig.fsti(15,22-15,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(15,32-15,50)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(15,32-15,50)
       (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named refinement_interpretation_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(198,29-198,66); use=PulseCore.IndirectionTheorySep.fst(198,29-198,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d07d538e734ba6879316547ab36fe134 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem)
      ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(198,43-198,63)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(198,43-198,63)
       (PulseCore.IndirectionTheorySep.disjoint_mem @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d07d538e734ba6879316547ab36fe134 @x2)))
    :qid refinement_interpretation_Tm_refine_d07d538e734ba6879316547ab36fe134))
  :named refinement_interpretation_Tm_refine_d07d538e734ba6879316547ab36fe134))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star__elim; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(290,9-290,116); use=PulseCore.IndirectionTheorySep.fst(290,9-290,116)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem))
      ;; def=PulseCore.IndirectionTheorySep.fst(290,33-290,57); use=PulseCore.IndirectionTheorySep.fst(290,33-290,57)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(290,33-290,57); use=PulseCore.IndirectionTheorySep.fst(290,33-290,57)
       (PulseCore.IndirectionTheorySep.disjoint_mem
        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)))
      ;; def=PulseCore.IndirectionTheorySep.fst(290,61-290,89); use=PulseCore.IndirectionTheorySep.fst(290,61-290,89)
      (=
       @x2
       (PulseCore.IndirectionTheorySep.join_premem
        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)))
      ;; def=PulseCore.IndirectionTheorySep.fst(290,93-290,101); use=PulseCore.IndirectionTheorySep.fst(290,93-290,101)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(290,93-290,101); use=PulseCore.IndirectionTheorySep.fst(290,93-290,101)
       (ApplyTT
        @x3
        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)))
      ;; def=PulseCore.IndirectionTheorySep.fst(290,105-290,113); use=PulseCore.IndirectionTheorySep.fst(290,105-290,113)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(290,105-290,113); use=PulseCore.IndirectionTheorySep.fst(290,105-290,113)
       (ApplyTT
        @x4
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_e98c94b532d086ebf8d36c1fbea45c86))
  :named refinement_interpretation_Tm_refine_e98c94b532d086ebf8d36c1fbea45c86))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fsti(83,23-83,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2))
      ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(83,36-83,50)
      (Valid
       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(83,36-83,50)
       (PulseCore.Heap2.disjoint @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
  :named refinement_interpretation_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
; refinement kinding
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_ext; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.KnotInstantiation.fsti(90,66-90,76)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(198,29-198,66); use=PulseCore.IndirectionTheorySep.fst(198,29-198,66)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_d07d538e734ba6879316547ab36fe134 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_d07d538e734ba6879316547ab36fe134 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_d07d538e734ba6879316547ab36fe134))
  :named refinement_kinding_Tm_refine_d07d538e734ba6879316547ab36fe134))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star__elim; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(290,9-290,116); use=PulseCore.IndirectionTheorySep.fst(290,9-290,116)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x0 @x1 @x2)
     (Tm_type
      (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x0 @x1 @x2)
       (Tm_type
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid refinement_kinding_Tm_refine_e98c94b532d086ebf8d36c1fbea45c86))
  :named refinement_kinding_Tm_refine_e98c94b532d086ebf8d36c1fbea45c86))
; subterm ordering
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
      PulseCore.KnotInstantiation.premem2)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
       PulseCore.KnotInstantiation.premem2))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Mkpremem2))
  :named subterm_ordering_PulseCore.KnotInstantiation.Mkpremem2))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x0)
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0))
    :pattern ((ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x0))
    :qid token_correspondence_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
  :named token_correspondence_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,4-15,12); use=PulseCore.BaseHeapSig.fsti(15,4-15,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.BaseHeapSig.mem @u0))
      (HasType @x2 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)))
     (HasType (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2) (PulseCore.BaseHeapSig.mem @u0)))
    :pattern ((PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2))
    :qid typing_PulseCore.BaseHeapSig.join_mem))
  :named typing_PulseCore.BaseHeapSig.join_mem))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,4-83,8); use=PulseCore.Heap2.fsti(83,4-83,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap2.heap @u0))
      (HasType @x2 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1)))
     (HasType (PulseCore.Heap2.join @u0 @x1 @x2) (PulseCore.Heap2.heap @u0)))
    :pattern ((PulseCore.Heap2.join @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.join))
  :named typing_PulseCore.Heap2.join))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(198,4-198,15); use=PulseCore.IndirectionTheorySep.fst(198,4-198,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 (Tm_refine_d07d538e734ba6879316547ab36fe134 @x0)))
     (HasType
      (PulseCore.IndirectionTheorySep.join_premem @x0 @x1)
      PulseCore.KnotInstantiation.premem))
    :pattern ((PulseCore.IndirectionTheorySep.join_premem @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.join_premem))
  :named typing_PulseCore.IndirectionTheorySep.join_premem))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(67,2-67,13); use=PulseCore.KnotInstantiation.fsti(67,2-67,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0)
      Pulse.Lib.Loc.loc_id))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0)
      Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(66,2-66,15); use=PulseCore.KnotInstantiation.fsti(66,2-66,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0)
      (FStar.Ghost.erased U_zero Prims.nat)))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(68,2-68,15); use=PulseCore.KnotInstantiation.fsti(68,2-68,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0)
      (PulseCore.MemoryAlt.mem U_zero)))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.credits_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(55,4-55,12); use=PulseCore.KnotInstantiation.fsti(55,4-55,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.credits_ @x0) Prims.nat))
    :pattern ((PulseCore.KnotInstantiation.credits_ @x0))
    :qid typing_PulseCore.KnotInstantiation.credits_))
  :named typing_PulseCore.KnotInstantiation.credits_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.pack; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(71,4-71,8); use=PulseCore.KnotInstantiation.fsti(71,4-71,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     (HasType (PulseCore.KnotInstantiation.pack @x0 @x1) PulseCore.KnotInstantiation.premem))
    :pattern ((PulseCore.KnotInstantiation.pack @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.pack))
  :named typing_PulseCore.KnotInstantiation.pack))
; typing_Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(204,6-207,36); use=PulseCore.IndirectionTheorySep.fst(204,6-207,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52 @x0 @x1)
     Tm_arrow_13b341e38a7af80f41935465e6f1c8e5)
    :pattern ((Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52 @x0 @x1))
    :qid typing_Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52))
  :named typing_Tm_abs_3d9cfe0fdf8b3d4e40b98052269c2f52))
; typing_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_premem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c Tm_arrow_0901993f86a11194fb44afbdf232bc68)
  :named typing_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop)
;   (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (w': PulseCore.IndirectionTheorySep.mem & PulseCore.IndirectionTheorySep.mem)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2))
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.mem_ok w'._2)).
;   (* - Subtyping check failed\n  - Expected type\n      is1: PulseCore.KnotInstantiation.premem{disjoint_mem w'._1 is1}\n    got type mem *)
;   PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType
        @x6
        (FStar.Pervasives.Native.tuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         PulseCore.IndirectionTheorySep.mem))
       (HasType
        @x7
        (Prims.squash
         (PulseCore.IndirectionTheorySep.disjoint_mem
          (FStar.Pervasives.Native.__proj__Mktuple2__item___1
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6)
          (FStar.Pervasives.Native.__proj__Mktuple2__item___2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6))))
       (HasType
        @x8
        (Prims.squash
         (PulseCore.IndirectionTheorySep.mem_ok
          (FStar.Pervasives.Native.__proj__Mktuple2__item___2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6)))))
      ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(368,78-368,83)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
        (PulseCore.IndirectionTheorySep.disjoint_mem
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          @x6)
         (FStar.Pervasives.Native.__proj__Mktuple2__item___2
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          @x6)))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




(declare-fun Tm_refine_6bc289d0caecbe2dacf13418085c53f3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
      (=
       @x2
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem
        @x3
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; haseq for Tm_refine_6bc289d0caecbe2dacf13418085c53f3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2))))
    :qid haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop)
;   (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (b: PulseCore.KnotInstantiation.premem)
;   (b: PulseCore.KnotInstantiation.premem)
;   (_: Prims.squash (any_result == (b, b))).
;   (* - Could not prove post-condition *) PulseCore.IndirectionTheorySep.hogs_bounded b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType @x6 PulseCore.KnotInstantiation.premem)
       (HasType @x7 PulseCore.KnotInstantiation.premem)
       (HasType @x8 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x5 @x6 @x7)))
      ;; def=PulseCore.IndirectionTheorySep.fst(370,9-370,24); use=PulseCore.IndirectionTheorySep.fst(370,2-370,8)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(370,9-370,24); use=PulseCore.IndirectionTheorySep.fst(370,2-370,8)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(370,9-370,24); use=PulseCore.IndirectionTheorySep.fst(370,2-370,8)
        (PulseCore.IndirectionTheorySep.hogs_bounded @x6))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




(declare-fun Tm_refine_6bc289d0caecbe2dacf13418085c53f3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
      (=
       @x2
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem
        @x3
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; haseq for Tm_refine_6bc289d0caecbe2dacf13418085c53f3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2))))
    :qid haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop) (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (b: PulseCore.KnotInstantiation.premem) (b: PulseCore.KnotInstantiation.premem)
;   (_: Prims.squash (any_result == (b, b))) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b)).
;   (* - Could not prove post-condition *) PulseCore.IndirectionTheorySep.hogs_bounded b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType @x6 PulseCore.KnotInstantiation.premem)
       (HasType @x7 PulseCore.KnotInstantiation.premem)
       (HasType @x8 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x5 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x6))))
      ;; def=PulseCore.IndirectionTheorySep.fst(371,9-371,24); use=PulseCore.IndirectionTheorySep.fst(371,2-371,8)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(371,9-371,24); use=PulseCore.IndirectionTheorySep.fst(371,2-371,8)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(371,9-371,24); use=PulseCore.IndirectionTheorySep.fst(371,2-371,8)
        (PulseCore.IndirectionTheorySep.hogs_bounded @x7))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




(declare-fun Tm_refine_6bc289d0caecbe2dacf13418085c53f3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
      (=
       @x2
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem
        @x3
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; haseq for Tm_refine_6bc289d0caecbe2dacf13418085c53f3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2))))
    :qid haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop) (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (b: PulseCore.KnotInstantiation.premem) (b: PulseCore.KnotInstantiation.premem)
;   (_: Prims.squash (any_result == (b, b))) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b)) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b)).
;   (* - Subtyping check failed\n  - Expected type mem got type PulseCore.KnotInstantiation.premem *)
;   PulseCore.IndirectionTheorySep.mem_ok b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType @x6 PulseCore.KnotInstantiation.premem)
       (HasType @x7 PulseCore.KnotInstantiation.premem)
       (HasType @x8 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x5 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x6)))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x7))))
      ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
        (PulseCore.IndirectionTheorySep.mem_ok @x6))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




(declare-fun Tm_refine_6bc289d0caecbe2dacf13418085c53f3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
      (=
       @x2
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem
        @x3
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; haseq for Tm_refine_6bc289d0caecbe2dacf13418085c53f3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2))))
    :qid haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))

; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop) (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (b: PulseCore.KnotInstantiation.premem) (b: PulseCore.KnotInstantiation.premem)
;   (_: Prims.squash (any_result == (b, b))) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b)) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result)).
;   (* - Subtyping check failed\n  - Expected type mem got type PulseCore.KnotInstantiation.premem *)
;   PulseCore.IndirectionTheorySep.mem_ok b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType @x6 PulseCore.KnotInstantiation.premem)
       (HasType @x7 PulseCore.KnotInstantiation.premem)
       (HasType @x8 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x5 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x6)))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x7)))
       (HasType @x13 PulseCore.KnotInstantiation.premem)
       (HasType @x14 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x6 @x13)))
      ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(372,6-372,8)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(372,6-372,8)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(372,6-372,8)
        (PulseCore.IndirectionTheorySep.mem_ok @x7))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




(declare-fun Tm_refine_6bc289d0caecbe2dacf13418085c53f3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
      (=
       @x2
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem
        @x3
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; haseq for Tm_refine_6bc289d0caecbe2dacf13418085c53f3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2))))
    :qid haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))


(declare-fun Tm_refine_9ee4af0b0d5793fd457a239dde28bccb (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named refinement_kinding_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
      (=
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem
        PulseCore.IndirectionTheorySep.mem
        @x2
        @x3)
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named refinement_interpretation_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; haseq for Tm_refine_9ee4af0b0d5793fd457a239dde28bccb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2))))
    :qid haseqTm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named haseqTm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop) (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (b: PulseCore.KnotInstantiation.premem) (b: PulseCore.KnotInstantiation.premem)
;   (_: Prims.squash (any_result == (b, b))) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b)) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result))
;   (any_result: PulseCore.IndirectionTheorySep.mem & PulseCore.IndirectionTheorySep.mem)
;   (_: Prims.squash ((b, b) == any_result)).
;   (* - Subtyping check failed\n  - Expected type\n      w':\n      (mem & mem)\n        { disjoint_mem w'._1 w'._2 /\ w == join_premem w'._1 w'._2 /\ p1 w'._1 /\\n          p2 w'._2 }\n    got type mem & mem *)
;   PulseCore.IndirectionTheorySep.disjoint_mem (b, b)._1 (b, b)._2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
      (@x18 Term))
    (! (implies
      (and
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType @x6 PulseCore.KnotInstantiation.premem)
       (HasType @x7 PulseCore.KnotInstantiation.premem)
       (HasType @x8 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x5 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x6)))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x7)))
       (HasType @x13 PulseCore.KnotInstantiation.premem)
       (HasType @x14 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x6 @x13))
       (HasType @x15 PulseCore.KnotInstantiation.premem)
       (HasType @x16 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x7 @x15))
       (HasType
        @x17
        (FStar.Pervasives.Native.tuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         PulseCore.IndirectionTheorySep.mem))
       (HasType @x18 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x6 @x7 @x17)))
      ;; def=PulseCore.IndirectionTheorySep.fst(368,27-368,51); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(368,27-368,51); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(368,27-368,51); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
        (PulseCore.IndirectionTheorySep.disjoint_mem
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          (FStar.Pervasives.Native.Mktuple2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6
           @x7))
         (FStar.Pervasives.Native.__proj__Mktuple2__item___2
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          (FStar.Pervasives.Native.Mktuple2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6
           @x7))))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




(declare-fun Tm_refine_6bc289d0caecbe2dacf13418085c53f3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
      (=
       @x2
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem
        @x3
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; haseq for Tm_refine_6bc289d0caecbe2dacf13418085c53f3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2))))
    :qid haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))


(declare-fun Tm_refine_9ee4af0b0d5793fd457a239dde28bccb (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named refinement_kinding_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
      (=
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem
        PulseCore.IndirectionTheorySep.mem
        @x2
        @x3)
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named refinement_interpretation_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; haseq for Tm_refine_9ee4af0b0d5793fd457a239dde28bccb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2))))
    :qid haseqTm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named haseqTm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop) (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (b: PulseCore.KnotInstantiation.premem) (b: PulseCore.KnotInstantiation.premem)
;   (_: Prims.squash (any_result == (b, b))) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b)) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result))
;   (any_result: PulseCore.IndirectionTheorySep.mem & PulseCore.IndirectionTheorySep.mem)
;   (_: Prims.squash ((b, b) == any_result)).
;   (* - Subtyping check failed\n  - Expected type\n      w':\n      (mem & mem)\n        { disjoint_mem w'._1 w'._2 /\ w == join_premem w'._1 w'._2 /\ p1 w'._1 /\\n          p2 w'._2 }\n    got type mem & mem *)
;   w == PulseCore.IndirectionTheorySep.join_premem (b, b)._1 (b, b)._2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
      (@x18 Term))
    (! (implies
      (and
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType @x6 PulseCore.KnotInstantiation.premem)
       (HasType @x7 PulseCore.KnotInstantiation.premem)
       (HasType @x8 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x5 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x6)))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x7)))
       (HasType @x13 PulseCore.KnotInstantiation.premem)
       (HasType @x14 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x6 @x13))
       (HasType @x15 PulseCore.KnotInstantiation.premem)
       (HasType @x16 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x7 @x15))
       (HasType
        @x17
        (FStar.Pervasives.Native.tuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         PulseCore.IndirectionTheorySep.mem))
       (HasType @x18 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x6 @x7 @x17)))
      ;; def=PulseCore.IndirectionTheorySep.fst(368,55-368,83); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(368,55-368,83); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
       (=
        @x2
        (PulseCore.IndirectionTheorySep.join_premem
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          (FStar.Pervasives.Native.Mktuple2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6
           @x7))
         (FStar.Pervasives.Native.__proj__Mktuple2__item___2
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          (FStar.Pervasives.Native.Mktuple2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6
           @x7))))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




(declare-fun Tm_refine_6bc289d0caecbe2dacf13418085c53f3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
      (=
       @x2
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem
        @x3
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; haseq for Tm_refine_6bc289d0caecbe2dacf13418085c53f3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2))))
    :qid haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))


(declare-fun Tm_refine_9ee4af0b0d5793fd457a239dde28bccb (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named refinement_kinding_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
      (=
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem
        PulseCore.IndirectionTheorySep.mem
        @x2
        @x3)
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named refinement_interpretation_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; haseq for Tm_refine_9ee4af0b0d5793fd457a239dde28bccb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2))))
    :qid haseqTm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named haseqTm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop) (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (b: PulseCore.KnotInstantiation.premem) (b: PulseCore.KnotInstantiation.premem)
;   (_: Prims.squash (any_result == (b, b))) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b)) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result))
;   (any_result: PulseCore.IndirectionTheorySep.mem & PulseCore.IndirectionTheorySep.mem)
;   (_: Prims.squash ((b, b) == any_result)).
;   (* - Subtyping check failed\n  - Expected type\n      w':\n      (mem & mem)\n        { disjoint_mem w'._1 w'._2 /\ w == join_premem w'._1 w'._2 /\ p1 w'._1 /\\n          p2 w'._2 }\n    got type mem & mem *)
;   p1 (b, b)._1
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
      (@x18 Term))
    (! (implies
      (and
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType @x6 PulseCore.KnotInstantiation.premem)
       (HasType @x7 PulseCore.KnotInstantiation.premem)
       (HasType @x8 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x5 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x6)))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x7)))
       (HasType @x13 PulseCore.KnotInstantiation.premem)
       (HasType @x14 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x6 @x13))
       (HasType @x15 PulseCore.KnotInstantiation.premem)
       (HasType @x16 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x7 @x15))
       (HasType
        @x17
        (FStar.Pervasives.Native.tuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         PulseCore.IndirectionTheorySep.mem))
       (HasType @x18 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x6 @x7 @x17)))
      ;; def=PulseCore.IndirectionTheorySep.fst(368,87-368,95); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(368,87-368,95); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(368,87-368,95); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
        (ApplyTT
         @x0
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          (FStar.Pervasives.Native.Mktuple2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6
           @x7))))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b816fbdaf99e5527c6775a4d806378ab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_kinding_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(367,41-367,53); use=PulseCore.IndirectionTheorySep.fst(367,41-367,53)
       (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named refinement_interpretation_Tm_refine_b816fbdaf99e5527c6775a4d806378ab))
; haseq for Tm_refine_b816fbdaf99e5527c6775a4d806378ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(367,31-367,56); use=PulseCore.IndirectionTheorySep.fst(367,31-367,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))))
    :qid haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))
  :named haseqTm_refine_b816fbdaf99e5527c6775a4d806378ab))




(declare-fun Tm_refine_6bc289d0caecbe2dacf13418085c53f3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_kinding_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
      (=
       @x2
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem
        @x3
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named refinement_interpretation_Tm_refine_6bc289d0caecbe2dacf13418085c53f3))
; haseq for Tm_refine_6bc289d0caecbe2dacf13418085c53f3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(369,6-369,12); use=PulseCore.IndirectionTheorySep.fst(369,6-369,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x0 @x1 @x2))))
    :qid haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))
  :named haseqTm_refine_6bc289d0caecbe2dacf13418085c53f3))


(declare-fun Tm_refine_9ee4af0b0d5793fd457a239dde28bccb (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named refinement_kinding_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
      (=
       (FStar.Pervasives.Native.Mktuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem
        PulseCore.IndirectionTheorySep.mem
        @x2
        @x3)
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named refinement_interpretation_Tm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; haseq for Tm_refine_9ee4af0b0d5793fd457a239dde28bccb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(368,9-372,4); use=PulseCore.IndirectionTheorySep.fst(368,112-372,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x0 @x1 @x2))))
    :qid haseqTm_refine_9ee4af0b0d5793fd457a239dde28bccb))
  :named haseqTm_refine_9ee4af0b0d5793fd457a239dde28bccb))
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop) (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (any_result: w: PulseCore.IndirectionTheorySep.mem{PulseCore.IndirectionTheorySep.star p1 p2 w})
;   (_: Prims.squash (w == any_result))
;   (any_result:
;   w':
;   (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;     { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;       w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ p1 w'._1 /\ p2 w'._2 })
;   (b: PulseCore.KnotInstantiation.premem) (b: PulseCore.KnotInstantiation.premem)
;   (_: Prims.squash (any_result == (b, b))) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b)) (pure_result: Prims.unit)
;   (_: Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded b))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result))
;   (any_result: PulseCore.KnotInstantiation.premem) (_: Prims.squash (b == any_result))
;   (any_result: PulseCore.IndirectionTheorySep.mem & PulseCore.IndirectionTheorySep.mem)
;   (_: Prims.squash ((b, b) == any_result)).
;   (* - Subtyping check failed\n  - Expected type\n      w':\n      (mem & mem)\n        { disjoint_mem w'._1 w'._2 /\ w == join_premem w'._1 w'._2 /\ p1 w'._1 /\\n          p2 w'._2 }\n    got type mem & mem *)
;   p2 (b, b)._2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_elim'’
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
      (@x18 Term))
    (! (implies
      (and
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x3 (Tm_refine_b816fbdaf99e5527c6775a4d806378ab @x0 @x1))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x5 (Tm_refine_e98c94b532d086ebf8d36c1fbea45c86 @x2 @x0 @x1))
       (HasType @x6 PulseCore.KnotInstantiation.premem)
       (HasType @x7 PulseCore.KnotInstantiation.premem)
       (HasType @x8 (Tm_refine_6bc289d0caecbe2dacf13418085c53f3 @x5 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x6)))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Prims.squash (PulseCore.IndirectionTheorySep.hogs_bounded @x7)))
       (HasType @x13 PulseCore.KnotInstantiation.premem)
       (HasType @x14 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x6 @x13))
       (HasType @x15 PulseCore.KnotInstantiation.premem)
       (HasType @x16 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x7 @x15))
       (HasType
        @x17
        (FStar.Pervasives.Native.tuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         PulseCore.IndirectionTheorySep.mem))
       (HasType @x18 (Tm_refine_9ee4af0b0d5793fd457a239dde28bccb @x6 @x7 @x17)))
      ;; def=PulseCore.IndirectionTheorySep.fst(368,99-368,107); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheorySep.fst(368,99-368,107); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(368,99-368,107); use=PulseCore.IndirectionTheorySep.fst(372,2-372,4)
        (ApplyTT
         @x1
         (FStar.Pervasives.Native.__proj__Mktuple2__item___2
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          PulseCore.IndirectionTheorySep.mem
          (FStar.Pervasives.Native.Mktuple2
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           PulseCore.IndirectionTheorySep.mem
           @x6
           @x7))))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.star_elim', 11)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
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
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop)
;   (p2: PulseCore.IndirectionTheorySep.slprop)
;   (w: PulseCore.KnotInstantiation.premem)
;   (w1: PulseCore.KnotInstantiation.premem)
;   (w2: PulseCore.KnotInstantiation.premem).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     PulseCore.IndirectionTheorySep.disjoint_mem w1 w2 /\
;     w == PulseCore.IndirectionTheorySep.join_premem w1 w2 /\ p1 w1 /\ p2 w2 /\
;     (forall (pure_result: Prims.unit). PulseCore.IndirectionTheorySep.star p1 p2 w ==> p pure_result
;     ) ==>
;     PulseCore.IndirectionTheorySep.disjoint_mem w1 w2 /\
;     w == PulseCore.IndirectionTheorySep.join_premem w1 w2 /\ p1 w1 /\ p2 w2 /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.IndirectionTheorySep.star_ p1 p2 w ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_intro’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 PulseCore.KnotInstantiation.premem)
       (HasType @x3 PulseCore.KnotInstantiation.premem)
       (HasType @x4 PulseCore.KnotInstantiation.premem))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.IndirectionTheorySep.fst(376,20-376,38); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
          (Valid
           ;; def=PulseCore.IndirectionTheorySep.fst(376,20-376,38); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
           (PulseCore.IndirectionTheorySep.disjoint_mem @x3 @x4))
          ;; def=PulseCore.IndirectionTheorySep.fst(376,42-376,64); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
          (= @x2 (PulseCore.IndirectionTheorySep.join_premem @x3 @x4))
          ;; def=PulseCore.IndirectionTheorySep.fst(376,68-376,73); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
          (Valid
           ;; def=PulseCore.IndirectionTheorySep.fst(376,68-376,73); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
           (ApplyTT @x0 @x3))
          ;; def=PulseCore.IndirectionTheorySep.fst(376,77-376,82); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
          (Valid
           ;; def=PulseCore.IndirectionTheorySep.fst(376,77-376,82); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
           (ApplyTT @x1 @x4))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=PulseCore.IndirectionTheorySep.fst(377,15-377,27); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
              (or
               label_2
               ;; def=PulseCore.IndirectionTheorySep.fst(377,15-377,27); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
               (Valid
                ;; def=PulseCore.IndirectionTheorySep.fst(377,15-377,27); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
                (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0) @x1) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
         (and
          ;; def=PulseCore.IndirectionTheorySep.fst(296,20-296,38); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
          (or
           label_3
           ;; def=PulseCore.IndirectionTheorySep.fst(296,20-296,38); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
           (Valid
            ;; def=PulseCore.IndirectionTheorySep.fst(296,20-296,38); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
            (PulseCore.IndirectionTheorySep.disjoint_mem @x3 @x4)))
          ;; def=PulseCore.IndirectionTheorySep.fst(296,42-296,64); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
          (or
           label_4
           ;; def=PulseCore.IndirectionTheorySep.fst(296,42-296,64); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
           (= @x2 (PulseCore.IndirectionTheorySep.join_premem @x3 @x4)))
          ;; def=PulseCore.IndirectionTheorySep.fst(296,68-296,73); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
          (or
           label_5
           ;; def=PulseCore.IndirectionTheorySep.fst(296,68-296,73); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
           (Valid
            ;; def=PulseCore.IndirectionTheorySep.fst(296,68-296,73); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
            (ApplyTT @x0 @x3)))
          ;; def=PulseCore.IndirectionTheorySep.fst(296,77-296,82); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
          (or
           label_6
           ;; def=PulseCore.IndirectionTheorySep.fst(296,77-296,82); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
           (Valid
            ;; def=PulseCore.IndirectionTheorySep.fst(296,77-296,82); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
            (ApplyTT @x1 @x4)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.unit)
              ;; def=PulseCore.IndirectionTheorySep.fst(297,15-297,28); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
              (Valid
               ;; def=PulseCore.IndirectionTheorySep.fst(297,15-297,28); use=PulseCore.IndirectionTheorySep.fst(378,2-378,13)
               (ApplyTT (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star_@tok @x0) @x1) @x2)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(378,2-378,27)
              (ApplyTT @x5 @x6)))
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

; QUERY ID: (PulseCore.IndirectionTheorySep.star_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.IndirectionTheorySep.slprop) (p2: PulseCore.IndirectionTheorySep.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.IndirectionTheorySep.star p1 p2 == PulseCore.IndirectionTheorySep.star p2 p1 ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         PulseCore.IndirectionTheorySep.star_ p1 p2 == PulseCore.IndirectionTheorySep.star_ p2 p1 ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_commutative’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.IndirectionTheorySep.fst(381,8-381,38); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
              (or
               label_2
               ;; def=PulseCore.IndirectionTheorySep.fst(381,8-381,38); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
               (=
                (PulseCore.IndirectionTheorySep.star @x0 @x1)
                (PulseCore.IndirectionTheorySep.star @x1 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=PulseCore.IndirectionTheorySep.fst(301,8-301,40); use=PulseCore.IndirectionTheorySep.fst(382,2-382,19)
             (=
              (PulseCore.IndirectionTheorySep.star_ @x0 @x1)
              (PulseCore.IndirectionTheorySep.star_ @x1 @x0)))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(382,2-382,25)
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

; QUERY ID: (PulseCore.IndirectionTheorySep.star_commutative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: PulseCore.IndirectionTheorySep.slprop)
;   (y: PulseCore.IndirectionTheorySep.slprop)
;   (z: PulseCore.IndirectionTheorySep.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.IndirectionTheorySep.star x (PulseCore.IndirectionTheorySep.star y z) ==
;         PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.star x y) z ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         PulseCore.IndirectionTheorySep.star_ x (PulseCore.IndirectionTheorySep.star_ y z) ==
;         PulseCore.IndirectionTheorySep.star_ (PulseCore.IndirectionTheorySep.star_ x y) z ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_assoc’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 PulseCore.IndirectionTheorySep.slprop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.IndirectionTheorySep.fst(385,8-385,48); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
              (or
               label_2
               ;; def=PulseCore.IndirectionTheorySep.fst(385,8-385,48); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
               (=
                (PulseCore.IndirectionTheorySep.star
                 @x0
                 (PulseCore.IndirectionTheorySep.star @x1 @x2))
                (PulseCore.IndirectionTheorySep.star
                 (PulseCore.IndirectionTheorySep.star @x0 @x1)
                 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=PulseCore.IndirectionTheorySep.fst(315,8-315,52); use=PulseCore.IndirectionTheorySep.fst(386,2-386,13)
             (=
              (PulseCore.IndirectionTheorySep.star_
               @x0
               (PulseCore.IndirectionTheorySep.star_ @x1 @x2))
              (PulseCore.IndirectionTheorySep.star_
               (PulseCore.IndirectionTheorySep.star_ @x0 @x1)
               @x2)))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(386,2-386,19)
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

; QUERY ID: (PulseCore.IndirectionTheorySep.star_assoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.empty_mem (Universe) Term)
(declare-fun PulseCore.Heap2.empty_heap (Universe) Term)
(declare-fun PulseCore.IndirectionTheorySep.empty (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.empty_for (Term) Term)
(declare-fun Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d () Term)
; Equation for PulseCore.BaseHeapSig.empty_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.empty_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(11,4-11,13); use=PulseCore.BaseHeapSig.fsti(11,4-11,13)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.empty_mem @u0) (PulseCore.Heap2.empty_heap @u0))
    :pattern ((PulseCore.BaseHeapSig.empty_mem @u0))
    :qid equation_PulseCore.BaseHeapSig.empty_mem))
  :named equation_PulseCore.BaseHeapSig.empty_mem))
; Equation for PulseCore.IndirectionTheorySep.empty
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(173,4-173,9); use=PulseCore.IndirectionTheorySep.fst(173,4-173,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.empty @x0 @x1)
     (PulseCore.KnotInstantiation.pack
      @x0
      (PulseCore.KnotInstantiation.Mkpremem2
       Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d
       (FStar.Ghost.hide U_zero Prims.nat (BoxInt 0))
       @x1
       (PulseCore.BaseHeapSig.empty_mem (U_succ (U_succ (U_succ U_zero)))))))
    :pattern ((PulseCore.IndirectionTheorySep.empty @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.empty))
  :named equation_PulseCore.IndirectionTheorySep.empty))
; Equation for PulseCore.IndirectionTheorySep.empty_for
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty_for; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(181,4-181,13); use=PulseCore.IndirectionTheorySep.fst(181,4-181,13)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.empty_for @x0)
     (PulseCore.IndirectionTheorySep.empty
      (FStar.Ghost.hide U_zero Prims.nat (PulseCore.KnotInstantiation.level_ @x0))
      (PulseCore.KnotInstantiation.current_loc_ @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.empty_for @x0))
    :qid equation_PulseCore.IndirectionTheorySep.empty_for))
  :named equation_PulseCore.IndirectionTheorySep.empty_for))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.empty_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(11,4-11,13); use=PulseCore.BaseHeapSig.fsti(11,4-11,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.empty_mem @u0) (PulseCore.BaseHeapSig.mem @u0))
    :pattern ((PulseCore.BaseHeapSig.empty_mem @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.empty_mem))
  :named function_token_typing_PulseCore.BaseHeapSig.empty_mem))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(49,4-49,14); use=PulseCore.Heap2.fsti(49,4-49,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.empty_heap @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid function_token_typing_PulseCore.Heap2.empty_heap))
  :named function_token_typing_PulseCore.Heap2.empty_heap))
; interpretation_Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(178,21-178,25); use=PulseCore.IndirectionTheorySep.fst(178,21-178,25)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d @x0)
     (PulseCore.KnotInstantiation.None PulseCore.KnotInstantiation.mem_pred))
    :pattern ((ApplyTT Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d @x0))
    :qid interpretation_Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d))
  :named interpretation_Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.empty_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(11,4-11,13); use=PulseCore.BaseHeapSig.fsti(11,4-11,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.empty_mem @u0) (PulseCore.BaseHeapSig.mem @u0))
    :pattern ((PulseCore.BaseHeapSig.empty_mem @u0))
    :qid typing_PulseCore.BaseHeapSig.empty_mem))
  :named typing_PulseCore.BaseHeapSig.empty_mem))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(49,4-49,14); use=PulseCore.Heap2.fsti(49,4-49,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.empty_heap @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid typing_PulseCore.Heap2.empty_heap))
  :named typing_PulseCore.Heap2.empty_heap))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(173,4-173,9); use=PulseCore.IndirectionTheorySep.fst(173,4-173,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat)) (HasType @x1 Pulse.Lib.Loc.loc_id))
     (HasType (PulseCore.IndirectionTheorySep.empty @x0 @x1) PulseCore.IndirectionTheorySep.mem))
    :pattern ((PulseCore.IndirectionTheorySep.empty @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.empty))
  :named typing_PulseCore.IndirectionTheorySep.empty))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty_for; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(181,4-181,13); use=PulseCore.IndirectionTheorySep.fst(181,4-181,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.IndirectionTheorySep.empty_for @x0) PulseCore.IndirectionTheorySep.mem))
    :pattern ((PulseCore.IndirectionTheorySep.empty_for @x0))
    :qid typing_PulseCore.IndirectionTheorySep.empty_for))
  :named typing_PulseCore.IndirectionTheorySep.empty_for))
; typing_Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d Tm_arrow_166b970d33733d7c1c08dfc09e6ab729)
  :named typing_Tm_abs_d32fc17d2ce2609aa4c4d96829be7c4d))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (w: PulseCore.KnotInstantiation.premem).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     PulseCore.Heap2.disjoint (PulseCore.KnotInstantiation.timeless_heap_of w)
;       PulseCore.Heap2.empty_heap /\
;     PulseCore.Heap2.join (PulseCore.KnotInstantiation.timeless_heap_of w) PulseCore.Heap2.empty_heap ==
;     PulseCore.KnotInstantiation.timeless_heap_of w ==>
;     (PulseCore.IndirectionTheorySep.mem_ok (PulseCore.IndirectionTheorySep.empty_for w) ==>
;       PulseCore.IndirectionTheorySep.disjoint_mem w (PulseCore.IndirectionTheorySep.empty_for w)) /\
;     (forall (return_val:
;         is1: PulseCore.KnotInstantiation.premem{PulseCore.IndirectionTheorySep.disjoint_mem w is1}).
;         return_val == PulseCore.IndirectionTheorySep.empty_for w ==>
;         (forall (pure_result: Prims.unit).
;             PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for w)
;               w /\
;             PulseCore.IndirectionTheorySep.join_premem w
;               (PulseCore.IndirectionTheorySep.empty_for w) ==
;             PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for w)
;               w ==>
;             PulseCore.IndirectionTheorySep.disjoint_mem w
;               (PulseCore.IndirectionTheorySep.empty_for w) /\
;             PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for w)
;               w))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let disjoint_empty’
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
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(389,5-389,15)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.unit)
          ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.IndirectionTheorySep.fst(389,5-389,15)
          (Valid
           ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.IndirectionTheorySep.fst(389,5-389,15)
           (PulseCore.Heap2.disjoint
            (U_succ (U_succ (U_succ U_zero)))
            (PulseCore.KnotInstantiation.timeless_heap_of @x0)
            (PulseCore.Heap2.empty_heap (U_succ (U_succ (U_succ U_zero))))))
          ;; def=PulseCore.Heap2.fsti(116,11-116,33); use=PulseCore.IndirectionTheorySep.fst(389,5-389,15)
          (=
           (PulseCore.Heap2.join
            (U_succ (U_succ (U_succ U_zero)))
            (PulseCore.KnotInstantiation.timeless_heap_of @x0)
            (PulseCore.Heap2.empty_heap (U_succ (U_succ (U_succ U_zero)))))
           (PulseCore.KnotInstantiation.timeless_heap_of @x0)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(389,2-390,41)
         (and
          (implies
           ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(390,28-390,41)
           (Valid
            ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(390,28-390,41)
            (PulseCore.IndirectionTheorySep.mem_ok (PulseCore.IndirectionTheorySep.empty_for @x0)))
           ;; def=PulseCore.IndirectionTheorySep.fst(218,55-218,75); use=PulseCore.IndirectionTheorySep.fst(390,28-390,41)
           (or
            label_1
            ;; def=PulseCore.IndirectionTheorySep.fst(218,55-218,75); use=PulseCore.IndirectionTheorySep.fst(390,28-390,41)
            (Valid
             ;; def=PulseCore.IndirectionTheorySep.fst(218,55-218,75); use=PulseCore.IndirectionTheorySep.fst(390,28-390,41)
             (PulseCore.IndirectionTheorySep.disjoint_mem
              @x0
              (PulseCore.IndirectionTheorySep.empty_for @x0)))))
          ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheorySep.fst(389,2-390,41)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Tm_refine_d07d538e734ba6879316547ab36fe134 @x0))
              ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheorySep.fst(389,2-390,41)
              (= @x2 (PulseCore.IndirectionTheorySep.empty_for @x0)))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(390,2-390,25)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.unit)
                 ;; def=PulseCore.IndirectionTheorySep.fst(219,11-219,31); use=PulseCore.IndirectionTheorySep.fst(390,2-390,25)
                 (Valid
                  ;; def=PulseCore.IndirectionTheorySep.fst(219,11-219,31); use=PulseCore.IndirectionTheorySep.fst(390,2-390,25)
                  (PulseCore.IndirectionTheorySep.disjoint_mem
                   (PulseCore.IndirectionTheorySep.empty_for @x0)
                   @x0))
                 ;; def=PulseCore.IndirectionTheorySep.fst(219,35-219,77); use=PulseCore.IndirectionTheorySep.fst(390,2-390,25)
                 (=
                  (PulseCore.IndirectionTheorySep.join_premem
                   @x0
                   (PulseCore.IndirectionTheorySep.empty_for @x0))
                  (PulseCore.IndirectionTheorySep.join_premem
                   (PulseCore.IndirectionTheorySep.empty_for @x0)
                   @x0)))
                ;; def=PulseCore.IndirectionTheorySep.fst(388,30-388,92); use=PulseCore.IndirectionTheorySep.fst(390,2-390,41)
                (and
                 ;; def=PulseCore.IndirectionTheorySep.fst(388,31-388,59); use=PulseCore.IndirectionTheorySep.fst(390,2-390,41)
                 (or
                  label_2
                  ;; def=PulseCore.IndirectionTheorySep.fst(388,31-388,59); use=PulseCore.IndirectionTheorySep.fst(390,2-390,41)
                  (Valid
                   ;; def=PulseCore.IndirectionTheorySep.fst(388,31-388,59); use=PulseCore.IndirectionTheorySep.fst(390,2-390,41)
                   (PulseCore.IndirectionTheorySep.disjoint_mem
                    @x0
                    (PulseCore.IndirectionTheorySep.empty_for @x0))))
                 ;; def=PulseCore.IndirectionTheorySep.fst(388,63-388,91); use=PulseCore.IndirectionTheorySep.fst(390,2-390,41)
                 (or
                  label_3
                  ;; def=PulseCore.IndirectionTheorySep.fst(388,63-388,91); use=PulseCore.IndirectionTheorySep.fst(390,2-390,41)
                  (Valid
                   ;; def=PulseCore.IndirectionTheorySep.fst(388,63-388,91); use=PulseCore.IndirectionTheorySep.fst(390,2-390,41)
                   (PulseCore.IndirectionTheorySep.disjoint_mem
                    (PulseCore.IndirectionTheorySep.empty_for @x0)
                    @x0)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheorySep.disjoint_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_259744545e737cf538f6a8346f4b57f5 (Term) Term)
; haseq for Tm_refine_259744545e737cf538f6a8346f4b57f5
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(388,30-388,92); use=PulseCore.IndirectionTheorySep.fst(388,30-388,92)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_259744545e737cf538f6a8346f4b57f5 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_259744545e737cf538f6a8346f4b57f5 @x0))))
    :qid haseqTm_refine_259744545e737cf538f6a8346f4b57f5))
  :named haseqTm_refine_259744545e737cf538f6a8346f4b57f5))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(388,30-388,92); use=PulseCore.IndirectionTheorySep.fst(388,30-388,92)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_259744545e737cf538f6a8346f4b57f5 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(388,31-388,59); use=PulseCore.IndirectionTheorySep.fst(388,31-388,59)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(388,31-388,59); use=PulseCore.IndirectionTheorySep.fst(388,31-388,59)
       (PulseCore.IndirectionTheorySep.disjoint_mem
        @x2
        (PulseCore.IndirectionTheorySep.empty_for @x2)))
      ;; def=PulseCore.IndirectionTheorySep.fst(388,63-388,91); use=PulseCore.IndirectionTheorySep.fst(388,63-388,91)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(388,63-388,91); use=PulseCore.IndirectionTheorySep.fst(388,63-388,91)
       (PulseCore.IndirectionTheorySep.disjoint_mem
        (PulseCore.IndirectionTheorySep.empty_for @x2)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_259744545e737cf538f6a8346f4b57f5 @x2)))
    :qid refinement_interpretation_Tm_refine_259744545e737cf538f6a8346f4b57f5))
  :named refinement_interpretation_Tm_refine_259744545e737cf538f6a8346f4b57f5))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint_empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(388,30-388,92); use=PulseCore.IndirectionTheorySep.fst(388,30-388,92)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_259744545e737cf538f6a8346f4b57f5 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_259744545e737cf538f6a8346f4b57f5 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_259744545e737cf538f6a8346f4b57f5))
  :named refinement_kinding_Tm_refine_259744545e737cf538f6a8346f4b57f5))
(push) ;; push{1
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_c9da23856456903232e777b4a7c5cb98 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,30-90,54); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c9da23856456903232e777b4a7c5cb98 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c9da23856456903232e777b4a7c5cb98 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c9da23856456903232e777b4a7c5cb98))
  :named refinement_kinding_Tm_refine_c9da23856456903232e777b4a7c5cb98))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,30-90,54); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c9da23856456903232e777b4a7c5cb98 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(90,30-90,54); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
      (=
       (PulseCore.KnotInstantiation.read
        (PulseCore.IndirectionTheorySep.join_premem
         (PulseCore.IndirectionTheorySep.empty_for @x2)
         @x2)
        @x3)
       (PulseCore.KnotInstantiation.read @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c9da23856456903232e777b4a7c5cb98 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c9da23856456903232e777b4a7c5cb98))
  :named refinement_interpretation_Tm_refine_c9da23856456903232e777b4a7c5cb98))
; haseq for Tm_refine_c9da23856456903232e777b4a7c5cb98
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,30-90,54); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c9da23856456903232e777b4a7c5cb98 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c9da23856456903232e777b4a7c5cb98 @x0 @x1))))
    :qid haseqTm_refine_c9da23856456903232e777b4a7c5cb98))
  :named haseqTm_refine_c9da23856456903232e777b4a7c5cb98))
; a: address -> squash (read (join_premem (empty_for w) w) a == read w a)
(declare-fun Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5 (Term) Term)
; kinding_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,12-90,54); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5))
  :named kinding_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,12-90,54); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5 @x2)))
    :qid PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5))
  :named PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5))
; interpretation_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,12-90,54); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5 @x1))
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(90,12-90,54); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.KnotInstantiation.address)
         (HasType (ApplyTT @x0 @x2) (Tm_refine_c9da23856456903232e777b4a7c5cb98 @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5 @x1)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5))
(declare-fun Tm_refine_cddf5838eb7ee43b64841f45ab11985a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_cddf5838eb7ee43b64841f45ab11985a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cddf5838eb7ee43b64841f45ab11985a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cddf5838eb7ee43b64841f45ab11985a))
  :named refinement_kinding_Tm_refine_cddf5838eb7ee43b64841f45ab11985a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cddf5838eb7ee43b64841f45ab11985a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
      (=
       (PulseCore.IndirectionTheorySep.join_premem
        (PulseCore.IndirectionTheorySep.empty_for @x2)
        @x2)
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cddf5838eb7ee43b64841f45ab11985a @x2)))
    :qid refinement_interpretation_Tm_refine_cddf5838eb7ee43b64841f45ab11985a))
  :named refinement_interpretation_Tm_refine_cddf5838eb7ee43b64841f45ab11985a))
; haseq for Tm_refine_cddf5838eb7ee43b64841f45ab11985a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cddf5838eb7ee43b64841f45ab11985a @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cddf5838eb7ee43b64841f45ab11985a @x0))))
    :qid haseqTm_refine_cddf5838eb7ee43b64841f45ab11985a))
  :named haseqTm_refine_cddf5838eb7ee43b64841f45ab11985a))
; Encoding query formula : forall (w: PulseCore.KnotInstantiation.premem).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheorySep.disjoint_mem w
;           (PulseCore.IndirectionTheorySep.empty_for w) /\
;         PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for w) w))
;     (any_result:
;     Prims.squash (PulseCore.IndirectionTheorySep.disjoint_mem w
;           (PulseCore.IndirectionTheorySep.empty_for w) /\
;         PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for w) w))
;     (pure_result: Prims.unit).
;     PulseCore.Heap2.disjoint (PulseCore.KnotInstantiation.timeless_heap_of w)
;       PulseCore.Heap2.empty_heap /\
;     PulseCore.Heap2.join (PulseCore.KnotInstantiation.timeless_heap_of w) PulseCore.Heap2.empty_heap ==
;     PulseCore.KnotInstantiation.timeless_heap_of w ==>
;     PulseCore.Heap2.disjoint (PulseCore.KnotInstantiation.timeless_heap_of w)
;       PulseCore.BaseHeapSig.empty_mem /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.disjoint PulseCore.BaseHeapSig.empty_mem
;           (PulseCore.KnotInstantiation.timeless_heap_of w) /\
;         PulseCore.Heap2.join (PulseCore.KnotInstantiation.timeless_heap_of w)
;           PulseCore.BaseHeapSig.empty_mem ==
;         PulseCore.Heap2.join PulseCore.BaseHeapSig.empty_mem
;           (PulseCore.KnotInstantiation.timeless_heap_of w) ==>
;         PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for w) w /\
;         (forall (any_result: PulseCore.KnotInstantiation.premem).
;             w == any_result ==>
;             (forall (any_result: PulseCore.KnotInstantiation.premem).
;                 PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for
;                       w)
;                   w ==
;                 any_result ==>
;                 PulseCore.KnotInstantiation.level_ (PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for
;                           w)
;                       w) ==
;                 PulseCore.KnotInstantiation.level_ w /\
;                 PulseCore.KnotInstantiation.credits_ (PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for
;                           w)
;                       w) ==
;                 PulseCore.KnotInstantiation.credits_ w /\
;                 PulseCore.KnotInstantiation.current_loc_ (PulseCore.IndirectionTheorySep.join_premem
;                       (PulseCore.IndirectionTheorySep.empty_for w)
;                       w) ==
;                 PulseCore.KnotInstantiation.current_loc_ w /\
;                 PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.IndirectionTheorySep.join_premem
;                       (PulseCore.IndirectionTheorySep.empty_for w)
;                       w) ==
;                 PulseCore.KnotInstantiation.timeless_heap_of w /\
;                 (forall (any_result: PulseCore.KnotInstantiation.premem).
;                     w == any_result ==>
;                     (forall (a: PulseCore.KnotInstantiation.address).
;                         (* - Could not prove post-condition *)
;                         PulseCore.KnotInstantiation.read (PulseCore.IndirectionTheorySep.join_premem
;                               (PulseCore.IndirectionTheorySep.empty_for w)
;                               w)
;                           a ==
;                         PulseCore.KnotInstantiation.read w a) /\
;                     (forall (any_result:
;                         (a: PulseCore.KnotInstantiation.address
;                             -> Prims.squash (PulseCore.KnotInstantiation.read (PulseCore.IndirectionTheorySep.join_premem
;                                         (PulseCore.IndirectionTheorySep.empty_for w)
;                                         w)
;                                     a ==
;                                   PulseCore.KnotInstantiation.read w a)))
;                         (any_result:
;                         Prims.squash (PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for
;                                   w)
;                               w ==
;                             w)).
;                         PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for
;                               w)
;                           w ==
;                         w ==>
;                         PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for
;                               w)
;                           w /\
;                         PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for
;                               w)
;                           w ==
;                         w)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_empty’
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
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_refine_259744545e737cf538f6a8346f4b57f5 @x0))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Tm_refine_259744545e737cf538f6a8346f4b57f5 @x0))
            ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(394,5-394,15)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Prims.unit)
                ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.IndirectionTheorySep.fst(394,5-394,15)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.IndirectionTheorySep.fst(394,5-394,15)
                 (PulseCore.Heap2.disjoint
                  (U_succ (U_succ (U_succ U_zero)))
                  (PulseCore.KnotInstantiation.timeless_heap_of @x0)
                  (PulseCore.Heap2.empty_heap (U_succ (U_succ (U_succ U_zero))))))
                ;; def=PulseCore.Heap2.fsti(116,11-116,33); use=PulseCore.IndirectionTheorySep.fst(394,5-394,15)
                (=
                 (PulseCore.Heap2.join
                  (U_succ (U_succ (U_succ U_zero)))
                  (PulseCore.KnotInstantiation.timeless_heap_of @x0)
                  (PulseCore.Heap2.empty_heap (U_succ (U_succ (U_succ U_zero)))))
                 (PulseCore.KnotInstantiation.timeless_heap_of @x0)))
               ;; def=Prims.fst(409,29-409,97); use=PulseCore.IndirectionTheorySep.fst(395,5-395,21)
               (and
                ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.IndirectionTheorySep.fst(395,5-395,21)
                (or
                 label_1
                 ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.IndirectionTheorySep.fst(395,5-395,21)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.IndirectionTheorySep.fst(395,5-395,21)
                  (PulseCore.Heap2.disjoint
                   (U_succ (U_succ (U_succ U_zero)))
                   (PulseCore.KnotInstantiation.timeless_heap_of @x0)
                   (PulseCore.BaseHeapSig.empty_mem (U_succ (U_succ (U_succ U_zero)))))))
                ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(395,5-395,21)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.IndirectionTheorySep.fst(395,5-395,21)
                    (Valid
                     ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.IndirectionTheorySep.fst(395,5-395,21)
                     (PulseCore.Heap2.disjoint
                      (U_succ (U_succ (U_succ U_zero)))
                      (PulseCore.BaseHeapSig.empty_mem (U_succ (U_succ (U_succ U_zero))))
                      (PulseCore.KnotInstantiation.timeless_heap_of @x0)))
                    ;; def=PulseCore.Heap2.fsti(92,7-92,31); use=PulseCore.IndirectionTheorySep.fst(395,5-395,21)
                    (=
                     (PulseCore.Heap2.join
                      (U_succ (U_succ (U_succ U_zero)))
                      (PulseCore.KnotInstantiation.timeless_heap_of @x0)
                      (PulseCore.BaseHeapSig.empty_mem (U_succ (U_succ (U_succ U_zero)))))
                     (PulseCore.Heap2.join
                      (U_succ (U_succ (U_succ U_zero)))
                      (PulseCore.BaseHeapSig.empty_mem (U_succ (U_succ (U_succ U_zero))))
                      (PulseCore.KnotInstantiation.timeless_heap_of @x0))))
                   ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                   (and
                    ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(396,37-396,38)
                    (or
                     label_2
                     ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(396,37-396,38)
                     (Valid
                      ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(396,37-396,38)
                      (PulseCore.IndirectionTheorySep.disjoint_mem
                       (PulseCore.IndirectionTheorySep.empty_for @x0)
                       @x0)))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 PulseCore.KnotInstantiation.premem)
                        ;; def=PulseCore.IndirectionTheorySep.fst(198,30-392,16); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                        (= @x0 @x5))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 PulseCore.KnotInstantiation.premem)
                           ;; def=PulseCore.KnotInstantiation.fsti(89,13-89,15); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                           (=
                            (PulseCore.IndirectionTheorySep.join_premem
                             (PulseCore.IndirectionTheorySep.empty_for @x0)
                             @x0)
                            @x6))
                          ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                          (and
                           ;; def=PulseCore.KnotInstantiation.fsti(89,39-89,61); use=PulseCore.IndirectionTheorySep.fst(396,40-396,41)
                           (or
                            label_3
                            ;; def=PulseCore.KnotInstantiation.fsti(89,39-89,61); use=PulseCore.IndirectionTheorySep.fst(396,40-396,41)
                            (=
                             (PulseCore.KnotInstantiation.level_
                              (PulseCore.IndirectionTheorySep.join_premem
                               (PulseCore.IndirectionTheorySep.empty_for @x0)
                               @x0))
                             (PulseCore.KnotInstantiation.level_ @x0)))
                           ;; def=PulseCore.KnotInstantiation.fsti(89,65-89,91); use=PulseCore.IndirectionTheorySep.fst(396,40-396,41)
                           (or
                            label_4
                            ;; def=PulseCore.KnotInstantiation.fsti(89,65-89,91); use=PulseCore.IndirectionTheorySep.fst(396,40-396,41)
                            (=
                             (PulseCore.KnotInstantiation.credits_
                              (PulseCore.IndirectionTheorySep.join_premem
                               (PulseCore.IndirectionTheorySep.empty_for @x0)
                               @x0))
                             (PulseCore.KnotInstantiation.credits_ @x0)))
                           ;; def=PulseCore.KnotInstantiation.fsti(89,95-89,129); use=PulseCore.IndirectionTheorySep.fst(396,40-396,41)
                           (or
                            label_5
                            ;; def=PulseCore.KnotInstantiation.fsti(89,95-89,129); use=PulseCore.IndirectionTheorySep.fst(396,40-396,41)
                            (=
                             (PulseCore.KnotInstantiation.current_loc_
                              (PulseCore.IndirectionTheorySep.join_premem
                               (PulseCore.IndirectionTheorySep.empty_for @x0)
                               @x0))
                             (PulseCore.KnotInstantiation.current_loc_ @x0)))
                           ;; def=PulseCore.KnotInstantiation.fsti(89,133-89,175); use=PulseCore.IndirectionTheorySep.fst(396,40-396,41)
                           (or
                            label_6
                            ;; def=PulseCore.KnotInstantiation.fsti(89,133-89,175); use=PulseCore.IndirectionTheorySep.fst(396,40-396,41)
                            (=
                             (PulseCore.KnotInstantiation.timeless_heap_of
                              (PulseCore.IndirectionTheorySep.join_premem
                               (PulseCore.IndirectionTheorySep.empty_for @x0)
                               @x0))
                             (PulseCore.KnotInstantiation.timeless_heap_of @x0)))
                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 PulseCore.KnotInstantiation.premem)
                               ;; def=PulseCore.KnotInstantiation.fsti(89,26-89,28); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                               (= @x0 @x7))
                              ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                              (and
                               ;; def=PulseCore.IndirectionTheorySep.fst(393,2-396,53); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                               (forall ((@x8 Term))
                                (! (implies
                                  (HasType @x8 PulseCore.KnotInstantiation.address)
                                  ;; def=PulseCore.KnotInstantiation.fsti(90,30-90,54); use=PulseCore.IndirectionTheorySep.fst(396,51-396,53)
                                  (or
                                   label_7
                                   ;; def=PulseCore.KnotInstantiation.fsti(90,30-90,54); use=PulseCore.IndirectionTheorySep.fst(396,51-396,53)
                                   (=
                                    (PulseCore.KnotInstantiation.read
                                     (PulseCore.IndirectionTheorySep.join_premem
                                      (PulseCore.IndirectionTheorySep.empty_for @x0)
                                      @x0)
                                     @x8)
                                    (PulseCore.KnotInstantiation.read @x0 @x8))))
                                 :qid @query.8))
                               ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                               (forall ((@x8 Term))
                                (! (implies
                                  (HasType @x8 (Tm_arrow_e2d480499efc785c6e72d5ac1870f2e5 @x0))
                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(393,2-396,53)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType @x9 (Tm_refine_cddf5838eb7ee43b64841f45ab11985a @x0))
                                      ;; def=PulseCore.KnotInstantiation.fsti(90,66-90,76); use=PulseCore.IndirectionTheorySep.fst(396,2-396,9)
                                      (=
                                       (PulseCore.IndirectionTheorySep.join_premem
                                        (PulseCore.IndirectionTheorySep.empty_for @x0)
                                        @x0)
                                       @x0))
                                     ;; def=PulseCore.IndirectionTheorySep.fst(392,26-392,92); use=PulseCore.IndirectionTheorySep.fst(396,2-396,53)
                                     (and
                                      ;; def=PulseCore.IndirectionTheorySep.fst(392,27-392,55); use=PulseCore.IndirectionTheorySep.fst(396,2-396,53)
                                      (or
                                       label_8
                                       ;; def=PulseCore.IndirectionTheorySep.fst(392,27-392,55); use=PulseCore.IndirectionTheorySep.fst(396,2-396,53)
                                       (Valid
                                        ;; def=PulseCore.IndirectionTheorySep.fst(392,27-392,55); use=PulseCore.IndirectionTheorySep.fst(396,2-396,53)
                                        (PulseCore.IndirectionTheorySep.disjoint_mem
                                         (PulseCore.IndirectionTheorySep.empty_for @x0)
                                         @x0)))
                                      ;; def=PulseCore.IndirectionTheorySep.fst(392,59-392,91); use=PulseCore.IndirectionTheorySep.fst(396,2-396,53)
                                      (or
                                       label_9
                                       ;; def=PulseCore.IndirectionTheorySep.fst(392,59-392,91); use=PulseCore.IndirectionTheorySep.fst(396,2-396,53)
                                       (=
                                        (PulseCore.IndirectionTheorySep.join_premem
                                         (PulseCore.IndirectionTheorySep.empty_for @x0)
                                         @x0)
                                        @x0))))
                                    :qid @query.10)))
                                 :qid @query.9))))
                             :qid @query.7))))
                         :qid @query.6)))
                      :qid @query.5))))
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

; QUERY ID: (PulseCore.IndirectionTheorySep.join_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_1a15a13daa58b06e5061bc040fa7114c (Term) Term)
; haseq for Tm_refine_1a15a13daa58b06e5061bc040fa7114c
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(392,26-392,92); use=PulseCore.IndirectionTheorySep.fst(392,26-392,92)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1a15a13daa58b06e5061bc040fa7114c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1a15a13daa58b06e5061bc040fa7114c @x0))))
    :qid haseqTm_refine_1a15a13daa58b06e5061bc040fa7114c))
  :named haseqTm_refine_1a15a13daa58b06e5061bc040fa7114c))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(392,26-392,92); use=PulseCore.IndirectionTheorySep.fst(392,26-392,92)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1a15a13daa58b06e5061bc040fa7114c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(392,27-392,55); use=PulseCore.IndirectionTheorySep.fst(392,27-392,55)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(392,27-392,55); use=PulseCore.IndirectionTheorySep.fst(392,27-392,55)
       (PulseCore.IndirectionTheorySep.disjoint_mem
        (PulseCore.IndirectionTheorySep.empty_for @x2)
        @x2))
      ;; def=PulseCore.IndirectionTheorySep.fst(392,59-392,91); use=PulseCore.IndirectionTheorySep.fst(392,59-392,91)
      (=
       (PulseCore.IndirectionTheorySep.join_premem
        (PulseCore.IndirectionTheorySep.empty_for @x2)
        @x2)
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1a15a13daa58b06e5061bc040fa7114c @x2)))
    :qid refinement_interpretation_Tm_refine_1a15a13daa58b06e5061bc040fa7114c))
  :named refinement_interpretation_Tm_refine_1a15a13daa58b06e5061bc040fa7114c))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_empty; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(392,26-392,92); use=PulseCore.IndirectionTheorySep.fst(392,26-392,92)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1a15a13daa58b06e5061bc040fa7114c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1a15a13daa58b06e5061bc040fa7114c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1a15a13daa58b06e5061bc040fa7114c))
  :named refinement_kinding_Tm_refine_1a15a13daa58b06e5061bc040fa7114c))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (w: PulseCore.KnotInstantiation.premem).
;   (PulseCore.IndirectionTheorySep.disjoint_mem w (PulseCore.IndirectionTheorySep.empty_for w) ==>
;     PulseCore.IndirectionTheorySep.mem_ok (PulseCore.IndirectionTheorySep.empty_for w) ==>
;     PulseCore.IndirectionTheorySep.disjoint_mem w (PulseCore.IndirectionTheorySep.empty_for w)) /\
;   (forall (b:
;       Prims.squash (PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for
;                 w)
;             w /\
;           PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for w) w ==
;           w))
;       (any_result:
;       Prims.squash (PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for
;                 w)
;             w /\
;           PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for w) w ==
;           w)).
;       (PulseCore.IndirectionTheorySep.mem_ok (PulseCore.IndirectionTheorySep.empty_for w) ==>
;         PulseCore.IndirectionTheorySep.disjoint_mem w (PulseCore.IndirectionTheorySep.empty_for w)) /\
;       (forall (return_val:
;           is1: PulseCore.KnotInstantiation.premem{PulseCore.IndirectionTheorySep.disjoint_mem w is1})
;         .
;           return_val == PulseCore.IndirectionTheorySep.empty_for w ==>
;           (forall (pure_result: Prims.unit).
;               PulseCore.IndirectionTheorySep.disjoint_mem (PulseCore.IndirectionTheorySep.empty_for w
;                   )
;                 w /\
;               PulseCore.IndirectionTheorySep.join_premem w
;                 (PulseCore.IndirectionTheorySep.empty_for w) ==
;               PulseCore.IndirectionTheorySep.join_premem (PulseCore.IndirectionTheorySep.empty_for w
;                 )
;                 w ==>
;               PulseCore.IndirectionTheorySep.disjoint_mem w
;                 (PulseCore.IndirectionTheorySep.empty_for w) /\
;               PulseCore.IndirectionTheorySep.join_premem w
;                 (PulseCore.IndirectionTheorySep.empty_for w) ==
;               w)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let empty_join’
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
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
      (and
       (implies
        (and
         ;; def=PulseCore.IndirectionTheorySep.fst(398,27-398,55); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(398,27-398,55); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
          (PulseCore.IndirectionTheorySep.disjoint_mem
           @x0
           (PulseCore.IndirectionTheorySep.empty_for @x0)))
         ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
          (PulseCore.IndirectionTheorySep.mem_ok (PulseCore.IndirectionTheorySep.empty_for @x0))))
        ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(398,73-398,86)
        (or
         label_1
         ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(198,43-198,63); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
          (PulseCore.IndirectionTheorySep.disjoint_mem
           @x0
           (PulseCore.IndirectionTheorySep.empty_for @x0)))))
       ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (Tm_refine_1a15a13daa58b06e5061bc040fa7114c @x0))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_refine_1a15a13daa58b06e5061bc040fa7114c @x0))
             ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
             (and
              (implies
               ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(400,28-400,41)
               (Valid
                ;; def=PulseCore.IndirectionTheorySep.fst(84,21-84,29); use=PulseCore.IndirectionTheorySep.fst(400,28-400,41)
                (PulseCore.IndirectionTheorySep.mem_ok
                 (PulseCore.IndirectionTheorySep.empty_for @x0)))
               ;; def=PulseCore.IndirectionTheorySep.fst(218,55-218,75); use=PulseCore.IndirectionTheorySep.fst(400,28-400,41)
               (or
                label_2
                ;; def=PulseCore.IndirectionTheorySep.fst(218,55-218,75); use=PulseCore.IndirectionTheorySep.fst(400,28-400,41)
                (Valid
                 ;; def=PulseCore.IndirectionTheorySep.fst(218,55-218,75); use=PulseCore.IndirectionTheorySep.fst(400,28-400,41)
                 (PulseCore.IndirectionTheorySep.disjoint_mem
                  @x0
                  (PulseCore.IndirectionTheorySep.empty_for @x0)))))
              ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Tm_refine_d07d538e734ba6879316547ab36fe134 @x0))
                  ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheorySep.fst(399,2-400,41)
                  (= @x3 (PulseCore.IndirectionTheorySep.empty_for @x0)))
                 ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(400,2-400,25)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=PulseCore.IndirectionTheorySep.fst(219,11-219,31); use=PulseCore.IndirectionTheorySep.fst(400,2-400,25)
                     (Valid
                      ;; def=PulseCore.IndirectionTheorySep.fst(219,11-219,31); use=PulseCore.IndirectionTheorySep.fst(400,2-400,25)
                      (PulseCore.IndirectionTheorySep.disjoint_mem
                       (PulseCore.IndirectionTheorySep.empty_for @x0)
                       @x0))
                     ;; def=PulseCore.IndirectionTheorySep.fst(219,35-219,77); use=PulseCore.IndirectionTheorySep.fst(400,2-400,25)
                     (=
                      (PulseCore.IndirectionTheorySep.join_premem
                       @x0
                       (PulseCore.IndirectionTheorySep.empty_for @x0))
                      (PulseCore.IndirectionTheorySep.join_premem
                       (PulseCore.IndirectionTheorySep.empty_for @x0)
                       @x0)))
                    ;; def=PulseCore.IndirectionTheorySep.fst(398,26-398,92); use=PulseCore.IndirectionTheorySep.fst(400,2-400,41)
                    (and
                     ;; def=PulseCore.IndirectionTheorySep.fst(398,27-398,55); use=PulseCore.IndirectionTheorySep.fst(400,2-400,41)
                     (or
                      label_3
                      ;; def=PulseCore.IndirectionTheorySep.fst(398,27-398,55); use=PulseCore.IndirectionTheorySep.fst(400,2-400,41)
                      (Valid
                       ;; def=PulseCore.IndirectionTheorySep.fst(398,27-398,55); use=PulseCore.IndirectionTheorySep.fst(400,2-400,41)
                       (PulseCore.IndirectionTheorySep.disjoint_mem
                        @x0
                        (PulseCore.IndirectionTheorySep.empty_for @x0))))
                     ;; def=PulseCore.IndirectionTheorySep.fst(398,59-398,91); use=PulseCore.IndirectionTheorySep.fst(400,2-400,41)
                     (or
                      label_4
                      ;; def=PulseCore.IndirectionTheorySep.fst(398,59-398,91); use=PulseCore.IndirectionTheorySep.fst(400,2-400,41)
                      (=
                       (PulseCore.IndirectionTheorySep.join_premem
                        @x0
                        (PulseCore.IndirectionTheorySep.empty_for @x0))
                       @x0))))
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

; QUERY ID: (PulseCore.IndirectionTheorySep.empty_join, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.age1_ (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.emp (Dummy_sort) Term)
(declare-fun PulseCore.IndirectionTheorySep.hereditary (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.max (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_le (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_le@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_pred_affine (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mk_slprop (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop_ok_ (Term) Term)
(declare-fun PulseCore.KnotInstantiation.age_to_ (Term Term) Term)
(declare-fun Tm_abs_13ba76e215d4f51af1236d54fe382eba () Term)
(declare-fun Tm_abs_494f67d3d2785ac4e7adad79c0124d7d (Term Term) Term)
(declare-fun Tm_abs_5f339e803bb418ce6f0d13ad44b64b52 (Term) Term)
(declare-fun Tm_abs_98df6468e5274e80202c23c067d93953 (Term) Term)
; a: premem -> b: premem -> prop
(declare-fun Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef () Term)
; _: premem -> prop
(declare-fun Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03 () Term)
(declare-fun Tm_refine_006f502666b42ae7b238ae3f195b8c19 (Term) Term)
(declare-fun Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4 () Term)
(declare-fun Tm_refine_bc51b392c366c79d0c72d05a0be01dfb (Term) Term)
(declare-fun Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f (Term Term) Term)
(declare-fun Tm_refine_f66c26341fa7ac9db575a1ab97c823a7 () Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.reveal_mem_le; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.mem_le@tok))
  :named @kick_partial_app_24e56d7de53fac6c798e90949227d3c3))
; interpretation_Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_le'; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(33,18-33,32); use=PulseCore.IndirectionTheorySep.fst(33,18-33,32)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(33,18-33,32); use=PulseCore.IndirectionTheorySep.fst(33,18-33,32)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.KnotInstantiation.premem)
          (HasType @x2 PulseCore.KnotInstantiation.premem))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheorySep.fst(33,18-33,32); use=PulseCore.IndirectionTheorySep.fst(33,18-33,32)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.KnotInstantiation.premem) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef))
; interpretation_Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(43,24-43,38); use=PulseCore.IndirectionTheorySep.fst(43,24-43,38)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(43,24-43,38); use=PulseCore.IndirectionTheorySep.fst(43,24-43,38)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.premem)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03))
; Equation for PulseCore.IndirectionTheorySep.hereditary
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hereditary; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(57,4-57,14); use=PulseCore.IndirectionTheorySep.fst(57,4-57,14)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.hereditary @x0)
     (Prims.l_Forall
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.KnotInstantiation.premem
      (Tm_abs_98df6468e5274e80202c23c067d93953 @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.hereditary @x0))
    :qid defn_equation_PulseCore.IndirectionTheorySep.hereditary))
  :named defn_equation_PulseCore.IndirectionTheorySep.hereditary))
; Equation for PulseCore.IndirectionTheorySep.mem_pred_affine
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(43,4-43,19); use=PulseCore.IndirectionTheorySep.fst(43,4-43,19)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.mem_pred_affine @x0)
     (Prims.l_Forall
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.KnotInstantiation.premem
      (Tm_abs_5f339e803bb418ce6f0d13ad44b64b52 @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.mem_pred_affine @x0))
    :qid defn_equation_PulseCore.IndirectionTheorySep.mem_pred_affine))
  :named defn_equation_PulseCore.IndirectionTheorySep.mem_pred_affine))
; Equation for PulseCore.IndirectionTheorySep.slprop_ok'
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop_ok'; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(60,4-60,14); use=PulseCore.IndirectionTheorySep.fst(60,4-60,14)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.slprop_ok_ @x0)
     (Prims.l_and
      (PulseCore.IndirectionTheorySep.hereditary @x0)
      (PulseCore.IndirectionTheorySep.mem_pred_affine @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.slprop_ok_ @x0))
    :qid defn_equation_PulseCore.IndirectionTheorySep.slprop_ok_))
  :named defn_equation_PulseCore.IndirectionTheorySep.slprop_ok_))
; Equation for PulseCore.IndirectionTheorySep.age1_
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.age1_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(53,4-53,9); use=PulseCore.IndirectionTheorySep.fst(53,4-53,9)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.age1_ @x0)
     (PulseCore.KnotInstantiation.age_to_
      @x0
      (FStar.Ghost.hide
       U_zero
       Prims.nat
       (PulseCore.IndirectionTheorySep.max
        (BoxInt 0)
        (Prims.op_Subtraction (PulseCore.KnotInstantiation.level_ @x0) (BoxInt 1))))))
    :pattern ((PulseCore.IndirectionTheorySep.age1_ @x0))
    :qid equation_PulseCore.IndirectionTheorySep.age1_))
  :named equation_PulseCore.IndirectionTheorySep.age1_))
; Equation for PulseCore.IndirectionTheorySep.emp
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.emp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(186,4-186,7); use=PulseCore.IndirectionTheorySep.fst(186,4-186,7)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.IndirectionTheorySep.fst(186,4-186,7); use=PulseCore.IndirectionTheorySep.fst(186,4-186,7)
     (PulseCore.IndirectionTheorySep.emp @u0)
     (PulseCore.IndirectionTheorySep.mk_slprop Tm_abs_13ba76e215d4f51af1236d54fe382eba))
    :pattern
     (;; def=PulseCore.IndirectionTheorySep.fst(186,4-186,7); use=PulseCore.IndirectionTheorySep.fst(186,4-186,7)
      (PulseCore.IndirectionTheorySep.emp @u0))
    :qid equation_PulseCore.IndirectionTheorySep.emp))
  :named equation_PulseCore.IndirectionTheorySep.emp))
; Equation for PulseCore.IndirectionTheorySep.hereditary
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hereditary; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(57,4-57,14); use=PulseCore.IndirectionTheorySep.fst(57,4-57,14)
  (forall ((@x0 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.hereditary @x0))
     ;; def=PulseCore.IndirectionTheorySep.fst(58,2-58,31); use=PulseCore.IndirectionTheorySep.fst(58,2-58,31)
     (forall ((@x1 Term))
      (! (implies
        (and
         (HasType @x1 PulseCore.KnotInstantiation.premem)
         ;; def=PulseCore.IndirectionTheorySep.fst(58,12-58,15); use=PulseCore.IndirectionTheorySep.fst(58,12-58,15)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(58,12-58,15); use=PulseCore.IndirectionTheorySep.fst(58,12-58,15)
          (ApplyTT @x0 @x1)))
        ;; def=PulseCore.IndirectionTheorySep.fst(58,20-58,31); use=PulseCore.IndirectionTheorySep.fst(58,20-58,31)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(58,20-58,31); use=PulseCore.IndirectionTheorySep.fst(58,20-58,31)
         (ApplyTT @x0 (PulseCore.IndirectionTheorySep.age1_ @x1))))
       :qid equation_PulseCore.IndirectionTheorySep.hereditary.1)))
    :pattern ((PulseCore.IndirectionTheorySep.hereditary @x0))
    :qid equation_PulseCore.IndirectionTheorySep.hereditary))
  :named equation_PulseCore.IndirectionTheorySep.hereditary))
; Equation for PulseCore.IndirectionTheorySep.max
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.max; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(46,4-46,7); use=PulseCore.IndirectionTheorySep.fst(46,4-46,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.max @x0 @x1)
     (let ((@lb2 (Prims.op_GreaterThan @x0 @x1))) (ite (= @lb2 (BoxBool true)) @x0 @x1)))
    :pattern ((PulseCore.IndirectionTheorySep.max @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.max))
  :named equation_PulseCore.IndirectionTheorySep.max))
; Equation for PulseCore.IndirectionTheorySep.mem_pred_affine
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(43,4-43,19); use=PulseCore.IndirectionTheorySep.fst(43,4-43,19)
  (forall ((@x0 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.mem_pred_affine @x0))
     ;; def=PulseCore.IndirectionTheorySep.fst(44,2-44,39); use=PulseCore.IndirectionTheorySep.fst(44,2-44,39)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 PulseCore.KnotInstantiation.premem)
         (HasType @x2 PulseCore.KnotInstantiation.premem)
         ;; def=PulseCore.IndirectionTheorySep.fst(44,14-44,24); use=PulseCore.IndirectionTheorySep.fst(44,14-44,24)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(44,14-44,24); use=PulseCore.IndirectionTheorySep.fst(44,14-44,24)
          (PulseCore.IndirectionTheorySep.mem_le @x1 @x2))
         ;; def=PulseCore.IndirectionTheorySep.fst(44,28-44,31); use=PulseCore.IndirectionTheorySep.fst(44,28-44,31)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(44,28-44,31); use=PulseCore.IndirectionTheorySep.fst(44,28-44,31)
          (ApplyTT @x0 @x1)))
        ;; def=PulseCore.IndirectionTheorySep.fst(44,36-44,39); use=PulseCore.IndirectionTheorySep.fst(44,36-44,39)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(44,36-44,39); use=PulseCore.IndirectionTheorySep.fst(44,36-44,39)
         (ApplyTT @x0 @x2)))
       :qid equation_PulseCore.IndirectionTheorySep.mem_pred_affine.1)))
    :pattern ((PulseCore.IndirectionTheorySep.mem_pred_affine @x0))
    :qid equation_PulseCore.IndirectionTheorySep.mem_pred_affine))
  :named equation_PulseCore.IndirectionTheorySep.mem_pred_affine))
; Equation for PulseCore.IndirectionTheorySep.mk_slprop
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mk_slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(108,4-108,13); use=PulseCore.IndirectionTheorySep.fst(108,4-108,13)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.mk_slprop @x0)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      U_zero
      PulseCore.KnotInstantiation.premem
      Tm_abs_489879e33d44f3d4936acefa7efa4b56
      @x0))
    :pattern ((PulseCore.IndirectionTheorySep.mk_slprop @x0))
    :qid equation_PulseCore.IndirectionTheorySep.mk_slprop))
  :named equation_PulseCore.IndirectionTheorySep.mk_slprop))
; Equation for PulseCore.IndirectionTheorySep.slprop_ok'
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop_ok'; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(60,4-60,14); use=PulseCore.IndirectionTheorySep.fst(60,4-60,14)
  (forall ((@x0 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.slprop_ok_ @x0))
     ;; def=PulseCore.IndirectionTheorySep.fst(60,44-60,77); use=PulseCore.IndirectionTheorySep.fst(60,44-60,77)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(60,44-60,56); use=PulseCore.IndirectionTheorySep.fst(60,44-60,56)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(60,44-60,56); use=PulseCore.IndirectionTheorySep.fst(60,44-60,56)
       (PulseCore.IndirectionTheorySep.hereditary @x0))
      ;; def=PulseCore.IndirectionTheorySep.fst(60,60-60,77); use=PulseCore.IndirectionTheorySep.fst(60,60-60,77)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(60,60-60,77); use=PulseCore.IndirectionTheorySep.fst(60,60-60,77)
       (PulseCore.IndirectionTheorySep.mem_pred_affine @x0))))
    :pattern ((PulseCore.IndirectionTheorySep.slprop_ok_ @x0))
    :qid equation_PulseCore.IndirectionTheorySep.slprop_ok_))
  :named equation_PulseCore.IndirectionTheorySep.slprop_ok_))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_le; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(40,24-40,30); use=PulseCore.IndirectionTheorySep.fst(40,24-40,30)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.IndirectionTheorySep.mem_le@tok Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef))
     ;; def=PulseCore.IndirectionTheorySep.fst(40,24-40,30); use=PulseCore.IndirectionTheorySep.fst(40,24-40,30)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.mem_le@tok @x1) @x2)
        (PulseCore.IndirectionTheorySep.mem_le @x1 @x2))
       :pattern ((PulseCore.IndirectionTheorySep.mem_le @x1 @x2))
       :qid function_token_typing_PulseCore.IndirectionTheorySep.mem_le.1)))
    :pattern ((ApplyTT @x0 PulseCore.IndirectionTheorySep.mem_le@tok))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.mem_le))
  :named function_token_typing_PulseCore.IndirectionTheorySep.mem_le))
; haseq for Tm_refine_006f502666b42ae7b238ae3f195b8c19
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.age1_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(53,24-53,63); use=PulseCore.IndirectionTheorySep.fst(53,24-53,63)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_006f502666b42ae7b238ae3f195b8c19 @x0)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.KnotInstantiation.premem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_006f502666b42ae7b238ae3f195b8c19 @x0))))
    :qid haseqTm_refine_006f502666b42ae7b238ae3f195b8c19))
  :named haseqTm_refine_006f502666b42ae7b238ae3f195b8c19))
; haseq for Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mk_slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4))
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)))
  :named haseqTm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4))
; haseq for Tm_refine_bc51b392c366c79d0c72d05a0be01dfb
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty_join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(398,26-398,92); use=PulseCore.IndirectionTheorySep.fst(398,26-398,92)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc51b392c366c79d0c72d05a0be01dfb @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bc51b392c366c79d0c72d05a0be01dfb @x0))))
    :qid haseqTm_refine_bc51b392c366c79d0c72d05a0be01dfb))
  :named haseqTm_refine_bc51b392c366c79d0c72d05a0be01dfb))
; haseq for Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(99,4-99,145); use=PulseCore.KnotInstantiation.fsti(99,4-99,145)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.KnotInstantiation.premem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1))))
    :qid haseqTm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
  :named haseqTm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
; haseq for Tm_refine_f66c26341fa7ac9db575a1ab97c823a7
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.reveal_slprop_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f66c26341fa7ac9db575a1ab97c823a7))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f66c26341fa7ac9db575a1ab97c823a7))
; interpretation_Tm_abs_13ba76e215d4f51af1236d54fe382eba
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.emp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(187,21-187,25); use=PulseCore.IndirectionTheorySep.fst(187,21-187,25)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_13ba76e215d4f51af1236d54fe382eba @x0) Prims.l_True)
    :pattern ((ApplyTT Tm_abs_13ba76e215d4f51af1236d54fe382eba @x0))
    :qid interpretation_Tm_abs_13ba76e215d4f51af1236d54fe382eba))
  :named interpretation_Tm_abs_13ba76e215d4f51af1236d54fe382eba))
; interpretation_Tm_abs_494f67d3d2785ac4e7adad79c0124d7d
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(44,11-44,39); use=PulseCore.IndirectionTheorySep.fst(44,11-44,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_494f67d3d2785ac4e7adad79c0124d7d @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.l_and (PulseCore.IndirectionTheorySep.mem_le @x1 @x0) (ApplyTT @x2 @x1))
      (ApplyTT @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_494f67d3d2785ac4e7adad79c0124d7d @x1 @x2) @x0))
    :qid interpretation_Tm_abs_494f67d3d2785ac4e7adad79c0124d7d))
  :named interpretation_Tm_abs_494f67d3d2785ac4e7adad79c0124d7d))
; interpretation_Tm_abs_5f339e803bb418ce6f0d13ad44b64b52
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(44,11-44,39); use=PulseCore.IndirectionTheorySep.fst(44,11-44,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5f339e803bb418ce6f0d13ad44b64b52 @x1) @x0)
     (Prims.l_Forall
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.KnotInstantiation.premem
      (Tm_abs_494f67d3d2785ac4e7adad79c0124d7d @x0 @x1)))
    :pattern ((ApplyTT (Tm_abs_5f339e803bb418ce6f0d13ad44b64b52 @x1) @x0))
    :qid interpretation_Tm_abs_5f339e803bb418ce6f0d13ad44b64b52))
  :named interpretation_Tm_abs_5f339e803bb418ce6f0d13ad44b64b52))
; interpretation_Tm_abs_98df6468e5274e80202c23c067d93953
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hereditary; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(58,2-58,31); use=PulseCore.IndirectionTheorySep.fst(58,2-58,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_98df6468e5274e80202c23c067d93953 @x1) @x0)
     (Prims.l_imp (ApplyTT @x1 @x0) (ApplyTT @x1 (PulseCore.IndirectionTheorySep.age1_ @x0))))
    :pattern ((ApplyTT (Tm_abs_98df6468e5274e80202c23c067d93953 @x1) @x0))
    :qid interpretation_Tm_abs_98df6468e5274e80202c23c067d93953))
  :named interpretation_Tm_abs_98df6468e5274e80202c23c067d93953))
; kinding_Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_le'; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_551ed30a1a0342d0b42c6db5467bfeef))
; kinding_Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(44,2-44,39); use=PulseCore.IndirectionTheorySep.fst(44,2-44,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       PulseCore.KnotInstantiation.premem
       (Tm_abs_5f339e803bb418ce6f0d13ad44b64b52 @x0)))
     ;; def=PulseCore.IndirectionTheorySep.fst(44,2-44,39); use=PulseCore.IndirectionTheorySep.fst(44,2-44,39)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 PulseCore.KnotInstantiation.premem)
         (HasType @x2 PulseCore.KnotInstantiation.premem)
         ;; def=PulseCore.IndirectionTheorySep.fst(44,14-44,24); use=PulseCore.IndirectionTheorySep.fst(44,14-44,24)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(44,14-44,24); use=PulseCore.IndirectionTheorySep.fst(44,14-44,24)
          (PulseCore.IndirectionTheorySep.mem_le @x1 @x2))
         ;; def=PulseCore.IndirectionTheorySep.fst(44,28-44,31); use=PulseCore.IndirectionTheorySep.fst(44,28-44,31)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(44,28-44,31); use=PulseCore.IndirectionTheorySep.fst(44,28-44,31)
          (ApplyTT @x0 @x1)))
        ;; def=PulseCore.IndirectionTheorySep.fst(44,36-44,39); use=PulseCore.IndirectionTheorySep.fst(44,36-44,39)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(44,36-44,39); use=PulseCore.IndirectionTheorySep.fst(44,36-44,39)
         (ApplyTT @x0 @x2)))
       :qid l_quant_interp_4949e4e616a21514f35fb73766f5c199.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        (Tm_abs_5f339e803bb418ce6f0d13ad44b64b52 @x0))))
    :qid l_quant_interp_4949e4e616a21514f35fb73766f5c199))
  :named l_quant_interp_4949e4e616a21514f35fb73766f5c199))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hereditary; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(58,2-58,31); use=PulseCore.IndirectionTheorySep.fst(58,2-58,31)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       PulseCore.KnotInstantiation.premem
       (Tm_abs_98df6468e5274e80202c23c067d93953 @x0)))
     ;; def=PulseCore.IndirectionTheorySep.fst(58,2-58,31); use=PulseCore.IndirectionTheorySep.fst(58,2-58,31)
     (forall ((@x1 Term))
      (! (implies
        (and
         (HasType @x1 PulseCore.KnotInstantiation.premem)
         ;; def=PulseCore.IndirectionTheorySep.fst(58,12-58,15); use=PulseCore.IndirectionTheorySep.fst(58,12-58,15)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fst(58,12-58,15); use=PulseCore.IndirectionTheorySep.fst(58,12-58,15)
          (ApplyTT @x0 @x1)))
        ;; def=PulseCore.IndirectionTheorySep.fst(58,20-58,31); use=PulseCore.IndirectionTheorySep.fst(58,20-58,31)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(58,20-58,31); use=PulseCore.IndirectionTheorySep.fst(58,20-58,31)
         (ApplyTT @x0 (PulseCore.IndirectionTheorySep.age1_ @x1))))
       :qid l_quant_interp_9eb0b9500596406f4c8b2e291a7c4c7a.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        (Tm_abs_98df6468e5274e80202c23c067d93953 @x0))))
    :qid l_quant_interp_9eb0b9500596406f4c8b2e291a7c4c7a))
  :named l_quant_interp_9eb0b9500596406f4c8b2e291a7c4c7a))
; Lemma: PulseCore.IndirectionTheorySep.age_to_age_to
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.age_to_age_to; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x2 (FStar.Ghost.erased U_zero Prims.nat))
      ;; def=PulseCore.IndirectionTheorySep.fst(49,20-49,26); use=PulseCore.IndirectionTheorySep.fst(49,20-49,26)
      (<=
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x2))
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x1))))
     ;; def=PulseCore.IndirectionTheorySep.fst(49,37-49,75); use=PulseCore.IndirectionTheorySep.fst(49,37-49,75)
     (=
      (PulseCore.KnotInstantiation.age_to_ (PulseCore.KnotInstantiation.age_to_ @x0 @x1) @x2)
      (PulseCore.KnotInstantiation.age_to_ @x0 @x2)))
    :pattern
     ((PulseCore.KnotInstantiation.age_to_ (PulseCore.KnotInstantiation.age_to_ @x0 @x1) @x2))
    :qid lemma_PulseCore.IndirectionTheorySep.age_to_age_to))
  :named lemma_PulseCore.IndirectionTheorySep.age_to_age_to))
; Lemma: PulseCore.IndirectionTheorySep.age_to_join
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.age_to_join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.premem)
      (HasType @x2 (FStar.Ghost.erased U_zero Prims.nat))
      ;; def=PulseCore.IndirectionTheorySep.fst(270,20-270,38); use=PulseCore.IndirectionTheorySep.fst(270,20-270,38)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(270,20-270,38); use=PulseCore.IndirectionTheorySep.fst(270,20-270,38)
       (PulseCore.IndirectionTheorySep.disjoint_mem @x0 @x1)))
     ;; def=PulseCore.IndirectionTheorySep.fst(271,15-272,82); use=PulseCore.IndirectionTheorySep.fst(271,15-272,82)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(271,15-271,57); use=PulseCore.IndirectionTheorySep.fst(271,15-271,57)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(271,15-271,57); use=PulseCore.IndirectionTheorySep.fst(271,15-271,57)
       (PulseCore.IndirectionTheorySep.disjoint_mem
        (PulseCore.KnotInstantiation.age_to_ @x0 @x2)
        (PulseCore.KnotInstantiation.age_to_ @x1 @x2)))
      ;; def=PulseCore.IndirectionTheorySep.fst(272,8-272,82); use=PulseCore.IndirectionTheorySep.fst(272,8-272,82)
      (=
       (PulseCore.KnotInstantiation.age_to_ (PulseCore.IndirectionTheorySep.join_premem @x0 @x1) @x2)
       (PulseCore.IndirectionTheorySep.join_premem
        (PulseCore.KnotInstantiation.age_to_ @x0 @x2)
        (PulseCore.KnotInstantiation.age_to_ @x1 @x2)))))
    :pattern
     ((PulseCore.KnotInstantiation.age_to_ (PulseCore.IndirectionTheorySep.join_premem @x0 @x1) @x2))
    :qid lemma_PulseCore.IndirectionTheorySep.age_to_join))
  :named lemma_PulseCore.IndirectionTheorySep.age_to_join))
; Lemma: PulseCore.KnotInstantiation.level_age_to_
;;; Fact-ids: Name PulseCore.KnotInstantiation.level_age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat)))
     ;; def=PulseCore.KnotInstantiation.fsti(106,10-106,44); use=PulseCore.KnotInstantiation.fsti(106,10-106,44)
     (=
      (PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.age_to_ @x0 @x1))
      (FStar.Ghost.reveal U_zero Prims.nat @x1)))
    :pattern ((PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.age_to_ @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.level_age_to_))
  :named lemma_PulseCore.KnotInstantiation.level_age_to_))
; Lemma: PulseCore.KnotInstantiation.read_age_to_
;;; Fact-ids: Name PulseCore.KnotInstantiation.read_age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x2 PulseCore.KnotInstantiation.address))
     ;; def=PulseCore.KnotInstantiation.fsti(102,10-102,72); use=PulseCore.KnotInstantiation.fsti(102,10-102,72)
     (=
      (PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.age_to_ @x0 @x1) @x2)
      (PulseCore.KnotInstantiation.map_hogs_val
       PulseCore.KnotInstantiation.mem_pred
       PulseCore.KnotInstantiation.mem_pred
       (PulseCore.KnotInstantiation.approx @x1)
       (PulseCore.KnotInstantiation.read @x0 @x2))))
    :pattern ((PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.age_to_ @x0 @x1) @x2))
    :qid lemma_PulseCore.KnotInstantiation.read_age_to_))
  :named lemma_PulseCore.KnotInstantiation.read_age_to_))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.age1_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(53,24-53,63); use=PulseCore.IndirectionTheorySep.fst(53,24-53,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_006f502666b42ae7b238ae3f195b8c19 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem)
      ;; def=PulseCore.IndirectionTheorySep.fst(53,36-53,61); use=PulseCore.IndirectionTheorySep.fst(53,36-53,61)
      (implies
       ;; def=PulseCore.IndirectionTheorySep.fst(53,36-53,49); use=PulseCore.IndirectionTheorySep.fst(53,36-53,49)
       (= (PulseCore.KnotInstantiation.level_ @x2) (BoxInt 0))
       ;; def=PulseCore.IndirectionTheorySep.fst(53,54-53,61); use=PulseCore.IndirectionTheorySep.fst(53,54-53,61)
       (= @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_006f502666b42ae7b238ae3f195b8c19 @x2)))
    :qid refinement_interpretation_Tm_refine_006f502666b42ae7b238ae3f195b8c19))
  :named refinement_interpretation_Tm_refine_006f502666b42ae7b238ae3f195b8c19))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mk_slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(108,14-108,50); use=PulseCore.IndirectionTheorySep.fst(108,14-108,50)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4)
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
      ;; def=PulseCore.IndirectionTheorySep.fst(108,35-108,47); use=PulseCore.IndirectionTheorySep.fst(108,35-108,47)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(108,35-108,47); use=PulseCore.IndirectionTheorySep.fst(108,35-108,47)
       (PulseCore.IndirectionTheorySep.slprop_ok_ @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4))
    :qid refinement_interpretation_Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4))
  :named refinement_interpretation_Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty_join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(398,26-398,92); use=PulseCore.IndirectionTheorySep.fst(398,26-398,92)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc51b392c366c79d0c72d05a0be01dfb @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(398,27-398,55); use=PulseCore.IndirectionTheorySep.fst(398,27-398,55)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(398,27-398,55); use=PulseCore.IndirectionTheorySep.fst(398,27-398,55)
       (PulseCore.IndirectionTheorySep.disjoint_mem
        @x2
        (PulseCore.IndirectionTheorySep.empty_for @x2)))
      ;; def=PulseCore.IndirectionTheorySep.fst(398,59-398,91); use=PulseCore.IndirectionTheorySep.fst(398,59-398,91)
      (=
       (PulseCore.IndirectionTheorySep.join_premem
        @x2
        (PulseCore.IndirectionTheorySep.empty_for @x2))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc51b392c366c79d0c72d05a0be01dfb @x2)))
    :qid refinement_interpretation_Tm_refine_bc51b392c366c79d0c72d05a0be01dfb))
  :named refinement_interpretation_Tm_refine_bc51b392c366c79d0c72d05a0be01dfb))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(99,4-99,145); use=PulseCore.KnotInstantiation.fsti(99,4-99,145)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem)
      ;; def=PulseCore.KnotInstantiation.fsti(99,15-99,39); use=PulseCore.KnotInstantiation.fsti(99,15-99,39)
      (= (PulseCore.KnotInstantiation.credits_ @x1) (PulseCore.KnotInstantiation.credits_ @x2))
      ;; def=PulseCore.KnotInstantiation.fsti(99,43-99,75); use=PulseCore.KnotInstantiation.fsti(99,43-99,75)
      (=
       (PulseCore.KnotInstantiation.current_loc_ @x1)
       (PulseCore.KnotInstantiation.current_loc_ @x2))
      ;; def=PulseCore.KnotInstantiation.fsti(99,79-99,119); use=PulseCore.KnotInstantiation.fsti(99,79-99,119)
      (=
       (PulseCore.KnotInstantiation.timeless_heap_of @x1)
       (PulseCore.KnotInstantiation.timeless_heap_of @x2))
      ;; def=PulseCore.KnotInstantiation.fsti(99,123-99,143); use=PulseCore.KnotInstantiation.fsti(99,123-99,143)
      (= (PulseCore.KnotInstantiation.level_ @x1) (FStar.Ghost.reveal U_zero Prims.nat @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
  :named refinement_interpretation_Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.reveal_slprop_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(62,33-62,85); use=PulseCore.IndirectionTheorySep.fst(62,33-62,85)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f66c26341fa7ac9db575a1ab97c823a7)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fst(62,33-62,85); use=PulseCore.IndirectionTheorySep.fst(62,33-62,85)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.KnotInstantiation.mem_pred)
         ;; def=PulseCore.IndirectionTheorySep.fst(62,57-62,84); use=PulseCore.IndirectionTheorySep.fst(62,57-62,84)
         (=
          (PulseCore.IndirectionTheorySep.slprop_ok @x2)
          (PulseCore.IndirectionTheorySep.slprop_ok_ @x2)))
        :qid refinement_interpretation_Tm_refine_f66c26341fa7ac9db575a1ab97c823a7.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f66c26341fa7ac9db575a1ab97c823a7))
    :qid refinement_interpretation_Tm_refine_f66c26341fa7ac9db575a1ab97c823a7))
  :named refinement_interpretation_Tm_refine_f66c26341fa7ac9db575a1ab97c823a7))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.age1_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(53,24-53,63); use=PulseCore.IndirectionTheorySep.fst(53,24-53,63)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_006f502666b42ae7b238ae3f195b8c19 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_006f502666b42ae7b238ae3f195b8c19 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_006f502666b42ae7b238ae3f195b8c19))
  :named refinement_kinding_Tm_refine_006f502666b42ae7b238ae3f195b8c19))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mk_slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.empty_join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(398,26-398,92); use=PulseCore.IndirectionTheorySep.fst(398,26-398,92)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_bc51b392c366c79d0c72d05a0be01dfb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bc51b392c366c79d0c72d05a0be01dfb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc51b392c366c79d0c72d05a0be01dfb))
  :named refinement_kinding_Tm_refine_bc51b392c366c79d0c72d05a0be01dfb))
; refinement kinding
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(99,4-99,145); use=PulseCore.KnotInstantiation.fsti(99,4-99,145)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
  :named refinement_kinding_Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.reveal_slprop_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType Tm_refine_f66c26341fa7ac9db575a1ab97c823a7 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f66c26341fa7ac9db575a1ab97c823a7))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_le; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(40,24-40,30); use=PulseCore.IndirectionTheorySep.fst(40,24-40,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.mem_le@tok @x0) @x1)
     (PulseCore.IndirectionTheorySep.mem_le @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.mem_le@tok @x0) @x1))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.mem_le))
  :named token_correspondence_PulseCore.IndirectionTheorySep.mem_le))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.age1_; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(53,4-53,9); use=PulseCore.IndirectionTheorySep.fst(53,4-53,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType
      (PulseCore.IndirectionTheorySep.age1_ @x0)
      (Tm_refine_006f502666b42ae7b238ae3f195b8c19 @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.age1_ @x0))
    :qid typing_PulseCore.IndirectionTheorySep.age1_))
  :named typing_PulseCore.IndirectionTheorySep.age1_))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.emp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(186,4-186,7); use=PulseCore.IndirectionTheorySep.fst(186,4-186,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.IndirectionTheorySep.emp @u0) PulseCore.IndirectionTheorySep.slprop)
    :pattern ((PulseCore.IndirectionTheorySep.emp @u0))
    :qid typing_PulseCore.IndirectionTheorySep.emp))
  :named typing_PulseCore.IndirectionTheorySep.emp))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hereditary; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(57,4-57,14); use=PulseCore.IndirectionTheorySep.fst(57,4-57,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
     (HasType (PulseCore.IndirectionTheorySep.hereditary @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.hereditary @x0))
    :qid typing_PulseCore.IndirectionTheorySep.hereditary))
  :named typing_PulseCore.IndirectionTheorySep.hereditary))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.max; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(46,4-46,7); use=PulseCore.IndirectionTheorySep.fst(46,4-46,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (PulseCore.IndirectionTheorySep.max @x0 @x1) Prims.int))
    :pattern ((PulseCore.IndirectionTheorySep.max @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.max))
  :named typing_PulseCore.IndirectionTheorySep.max))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_le; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(40,24-40,30); use=PulseCore.IndirectionTheorySep.fst(40,24-40,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.premem))
     (HasType (PulseCore.IndirectionTheorySep.mem_le @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.mem_le @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.mem_le))
  :named typing_PulseCore.IndirectionTheorySep.mem_le))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(43,4-43,19); use=PulseCore.IndirectionTheorySep.fst(43,4-43,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
     (HasType (PulseCore.IndirectionTheorySep.mem_pred_affine @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.mem_pred_affine @x0))
    :qid typing_PulseCore.IndirectionTheorySep.mem_pred_affine))
  :named typing_PulseCore.IndirectionTheorySep.mem_pred_affine))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mk_slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(108,4-108,13); use=PulseCore.IndirectionTheorySep.fst(108,4-108,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_6d6d23c2b65f3e0e09fac71f27fc91f4)
     (HasType (PulseCore.IndirectionTheorySep.mk_slprop @x0) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.mk_slprop @x0))
    :qid typing_PulseCore.IndirectionTheorySep.mk_slprop))
  :named typing_PulseCore.IndirectionTheorySep.mk_slprop))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop_ok'; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(60,4-60,14); use=PulseCore.IndirectionTheorySep.fst(60,4-60,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
     (HasType (PulseCore.IndirectionTheorySep.slprop_ok_ @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.slprop_ok_ @x0))
    :qid typing_PulseCore.IndirectionTheorySep.slprop_ok_))
  :named typing_PulseCore.IndirectionTheorySep.slprop_ok_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(98,4-98,11); use=PulseCore.KnotInstantiation.fsti(98,4-98,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat)))
     (HasType
      (PulseCore.KnotInstantiation.age_to_ @x0 @x1)
      (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.age_to_ @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.age_to_))
  :named typing_PulseCore.KnotInstantiation.age_to_))
; typing_Tm_abs_13ba76e215d4f51af1236d54fe382eba
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.emp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType Tm_abs_13ba76e215d4f51af1236d54fe382eba Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
  :named typing_Tm_abs_13ba76e215d4f51af1236d54fe382eba))
; typing_Tm_abs_494f67d3d2785ac4e7adad79c0124d7d
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(44,11-44,39); use=PulseCore.IndirectionTheorySep.fst(44,11-44,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_494f67d3d2785ac4e7adad79c0124d7d @x0 @x1)
     Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
    :pattern ((Tm_abs_494f67d3d2785ac4e7adad79c0124d7d @x0 @x1))
    :qid typing_Tm_abs_494f67d3d2785ac4e7adad79c0124d7d))
  :named typing_Tm_abs_494f67d3d2785ac4e7adad79c0124d7d))
; typing_Tm_abs_5f339e803bb418ce6f0d13ad44b64b52
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_pred_affine; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(44,11-44,39); use=PulseCore.IndirectionTheorySep.fst(44,11-44,39)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5f339e803bb418ce6f0d13ad44b64b52 @x0)
     Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
    :pattern ((Tm_abs_5f339e803bb418ce6f0d13ad44b64b52 @x0))
    :qid typing_Tm_abs_5f339e803bb418ce6f0d13ad44b64b52))
  :named typing_Tm_abs_5f339e803bb418ce6f0d13ad44b64b52))
; typing_Tm_abs_98df6468e5274e80202c23c067d93953
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hereditary; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(58,2-58,31); use=PulseCore.IndirectionTheorySep.fst(58,2-58,31)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_98df6468e5274e80202c23c067d93953 @x0)
     Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
    :pattern ((Tm_abs_98df6468e5274e80202c23c067d93953 @x0))
    :qid typing_Tm_abs_98df6468e5274e80202c23c067d93953))
  :named typing_Tm_abs_98df6468e5274e80202c23c067d93953))
(push) ;; push{1
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; _: squash (x w) -> squash (star x emp w)
(declare-fun Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5 (Term Term) Term)
; kinding_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5))
  :named kinding_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5 @x2 @x3)))
    :qid PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5))
  :named PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5))
; interpretation_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5 @x1 @x2))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash (ApplyTT @x1 @x2)))
         (HasType
          (ApplyTT @x0 @x3)
          (Prims.squash
           (ApplyTT
            (ApplyTT
             (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x1)
             (PulseCore.IndirectionTheorySep.emp Dummy_value))
            @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5 @x1 @x2)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5))

(declare-fun Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3))
  :named refinement_kinding_Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
      (implies
       ;; def=PulseCore.IndirectionTheorySep.fst(404,14-404,17); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(404,14-404,17); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
        (ApplyTT @x2 @x3))
       ;; def=PulseCore.IndirectionTheorySep.fst(404,22-404,34); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(404,22-404,34); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
        (ApplyTT
         (ApplyTT
          (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2)
          (PulseCore.IndirectionTheorySep.emp Dummy_value))
         @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3))
  :named refinement_interpretation_Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3))
; haseq for Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 @x0 @x1))))
    :qid haseqTm_refine_47ec07ba8fafe37c867fc3d28be90fe3))
  :named haseqTm_refine_47ec07ba8fafe37c867fc3d28be90fe3))




(declare-fun Tm_refine_02cfccbbc36d8af087a878351ba19d9f (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(361,9-361,116); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_02cfccbbc36d8af087a878351ba19d9f @x0 @x1)
     (Tm_type
      (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_refine_02cfccbbc36d8af087a878351ba19d9f @x0 @x1)
       (Tm_type
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid refinement_kinding_Tm_refine_02cfccbbc36d8af087a878351ba19d9f))
  :named refinement_kinding_Tm_refine_02cfccbbc36d8af087a878351ba19d9f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(361,9-361,116); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_02cfccbbc36d8af087a878351ba19d9f @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem))
      ;; def=PulseCore.IndirectionTheorySep.fst(361,33-361,57); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(361,33-361,57); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
       (PulseCore.IndirectionTheorySep.disjoint_mem
        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)))
      ;; def=PulseCore.IndirectionTheorySep.fst(361,61-361,89); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
      (=
       @x2
       (PulseCore.IndirectionTheorySep.join_premem
        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)))
      ;; def=PulseCore.IndirectionTheorySep.fst(361,93-361,101); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(361,93-361,101); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
       (ApplyTT
        @x3
        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)))
      ;; def=PulseCore.IndirectionTheorySep.fst(361,105-361,113); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fst(361,105-361,113); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
       (ApplyTT
        (PulseCore.IndirectionTheorySep.emp Dummy_value)
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.KnotInstantiation.premem
         PulseCore.KnotInstantiation.premem
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_02cfccbbc36d8af087a878351ba19d9f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_02cfccbbc36d8af087a878351ba19d9f))
  :named refinement_interpretation_Tm_refine_02cfccbbc36d8af087a878351ba19d9f))
; haseq for Tm_refine_02cfccbbc36d8af087a878351ba19d9f
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(361,9-361,116); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (Tm_refine_02cfccbbc36d8af087a878351ba19d9f @x0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (FStar.Pervasives.Native.tuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.KnotInstantiation.premem
        PulseCore.KnotInstantiation.premem))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (Tm_refine_02cfccbbc36d8af087a878351ba19d9f @x0 @x1))))
    :qid haseqTm_refine_02cfccbbc36d8af087a878351ba19d9f))
  :named haseqTm_refine_02cfccbbc36d8af087a878351ba19d9f))




; _: squash (star x emp w) -> squash (x w)
(declare-fun Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc (Term Term) Term)
; kinding_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc))
  :named kinding_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc @x2 @x3)))
    :qid PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc))
  :named PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc))
; interpretation_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc @x1 @x2))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (Prims.squash
           (ApplyTT
            (ApplyTT
             (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x1)
             (PulseCore.IndirectionTheorySep.emp Dummy_value))
            @x2)))
         (HasType (ApplyTT @x0 @x3) (Prims.squash (ApplyTT @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc @x1 @x2)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc))

(declare-fun Tm_refine_faa931b89e2ec84995962bd66300d38a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_faa931b89e2ec84995962bd66300d38a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_faa931b89e2ec84995962bd66300d38a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_faa931b89e2ec84995962bd66300d38a))
  :named refinement_kinding_Tm_refine_faa931b89e2ec84995962bd66300d38a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_faa931b89e2ec84995962bd66300d38a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
      (implies
       ;; def=PulseCore.IndirectionTheorySep.fst(409,14-409,26); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(409,14-409,26); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
        (ApplyTT
         (ApplyTT
          (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2)
          (PulseCore.IndirectionTheorySep.emp Dummy_value))
         @x3))
       ;; def=PulseCore.IndirectionTheorySep.fst(409,31-409,34); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fst(409,31-409,34); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
        (ApplyTT @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_faa931b89e2ec84995962bd66300d38a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_faa931b89e2ec84995962bd66300d38a))
  :named refinement_interpretation_Tm_refine_faa931b89e2ec84995962bd66300d38a))
; haseq for Tm_refine_faa931b89e2ec84995962bd66300d38a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_faa931b89e2ec84995962bd66300d38a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_faa931b89e2ec84995962bd66300d38a @x0 @x1))))
    :qid haseqTm_refine_faa931b89e2ec84995962bd66300d38a))
  :named haseqTm_refine_faa931b89e2ec84995962bd66300d38a))



(declare-fun Tm_refine_6f2e3da53a7009e1cafde778cf4a3418 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6f2e3da53a7009e1cafde778cf4a3418 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6f2e3da53a7009e1cafde778cf4a3418 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6f2e3da53a7009e1cafde778cf4a3418))
  :named refinement_kinding_Tm_refine_6f2e3da53a7009e1cafde778cf4a3418))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f2e3da53a7009e1cafde778cf4a3418 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
      (iff
       ;; def=PulseCore.KnotInstantiation.fsti(92,58-92,61); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
       (Valid
        ;; def=PulseCore.KnotInstantiation.fsti(92,58-92,61); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
        (ApplyTT
         (ApplyTT
          (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x2)
          (PulseCore.IndirectionTheorySep.emp Dummy_value))
         @x3))
       ;; def=PulseCore.KnotInstantiation.fsti(92,67-92,70); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
       (Valid
        ;; def=PulseCore.KnotInstantiation.fsti(92,67-92,70); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
        (ApplyTT @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6f2e3da53a7009e1cafde778cf4a3418 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6f2e3da53a7009e1cafde778cf4a3418))
  :named refinement_interpretation_Tm_refine_6f2e3da53a7009e1cafde778cf4a3418))
; haseq for Tm_refine_6f2e3da53a7009e1cafde778cf4a3418
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6f2e3da53a7009e1cafde778cf4a3418 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6f2e3da53a7009e1cafde778cf4a3418 @x0 @x1))))
    :qid haseqTm_refine_6f2e3da53a7009e1cafde778cf4a3418))
  :named haseqTm_refine_6f2e3da53a7009e1cafde778cf4a3418))
; w: premem -> squash (star x emp w <==> x w)
(declare-fun Tm_arrow_70aa1324d77f17ae30c7e674798414a2 (Term) Term)
; kinding_Tm_arrow_70aa1324d77f17ae30c7e674798414a2
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,40-92,71); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_70aa1324d77f17ae30c7e674798414a2 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_70aa1324d77f17ae30c7e674798414a2 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_70aa1324d77f17ae30c7e674798414a2))
  :named kinding_Tm_arrow_70aa1324d77f17ae30c7e674798414a2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,40-92,71); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_70aa1324d77f17ae30c7e674798414a2 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_70aa1324d77f17ae30c7e674798414a2 @x2)))
    :qid PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_70aa1324d77f17ae30c7e674798414a2))
  :named PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_70aa1324d77f17ae30c7e674798414a2))
; interpretation_Tm_arrow_70aa1324d77f17ae30c7e674798414a2
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,40-92,71); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_70aa1324d77f17ae30c7e674798414a2 @x1))
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(92,40-92,71); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.KnotInstantiation.premem)
         (HasType (ApplyTT @x0 @x2) (Tm_refine_6f2e3da53a7009e1cafde778cf4a3418 @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_70aa1324d77f17ae30c7e674798414a2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_70aa1324d77f17ae30c7e674798414a2 @x1)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_70aa1324d77f17ae30c7e674798414a2))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_70aa1324d77f17ae30c7e674798414a2))
(declare-fun Tm_refine_65fb39a49d90c3daba19385632437439 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_65fb39a49d90c3daba19385632437439 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_65fb39a49d90c3daba19385632437439 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_65fb39a49d90c3daba19385632437439))
  :named refinement_kinding_Tm_refine_65fb39a49d90c3daba19385632437439))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_65fb39a49d90c3daba19385632437439 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
      (=
       (PulseCore.IndirectionTheorySep.star @x2 (PulseCore.IndirectionTheorySep.emp Dummy_value))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_65fb39a49d90c3daba19385632437439 @x2)))
    :qid refinement_interpretation_Tm_refine_65fb39a49d90c3daba19385632437439))
  :named refinement_interpretation_Tm_refine_65fb39a49d90c3daba19385632437439))
; haseq for Tm_refine_65fb39a49d90c3daba19385632437439
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_65fb39a49d90c3daba19385632437439 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_65fb39a49d90c3daba19385632437439 @x0))))
    :qid haseqTm_refine_65fb39a49d90c3daba19385632437439))
  :named haseqTm_refine_65fb39a49d90c3daba19385632437439))
; Encoding query formula : forall (x: PulseCore.IndirectionTheorySep.slprop).
;   (* - Could not prove post-condition *)
;   (forall (w: PulseCore.KnotInstantiation.premem).
;       (* - Could not prove post-condition *)
;       (forall (_: Prims.squash (x w)).
;           (* - Could not prove post-condition *)
;           forall (b: PulseCore.IndirectionTheorySep.mem).
;             PulseCore.IndirectionTheorySep.empty_for w == b ==>
;             (forall (b:
;                 Prims.squash (PulseCore.IndirectionTheorySep.disjoint_mem w
;                       (PulseCore.IndirectionTheorySep.empty_for w) /\
;                     PulseCore.IndirectionTheorySep.join_premem w
;                       (PulseCore.IndirectionTheorySep.empty_for w) ==
;                     w))
;                 (any_result:
;                 Prims.squash (PulseCore.IndirectionTheorySep.disjoint_mem w
;                       (PulseCore.IndirectionTheorySep.empty_for w) /\
;                     PulseCore.IndirectionTheorySep.join_premem w
;                       (PulseCore.IndirectionTheorySep.empty_for w) ==
;                     w)).
;                 PulseCore.IndirectionTheorySep.disjoint_mem w b /\
;                 w == PulseCore.IndirectionTheorySep.join_premem w b /\ x w /\
;                 PulseCore.IndirectionTheorySep.emp b /\
;                 (forall (pure_result: Prims.unit).
;                     PulseCore.IndirectionTheorySep.star_ x PulseCore.IndirectionTheorySep.emp w ==>
;                     PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp w))) /\
;       (forall (any_result:
;           (_: Prims.squash (x w)
;               -> Prims.squash (PulseCore.IndirectionTheorySep.star x
;                       PulseCore.IndirectionTheorySep.emp
;                       w)))
;           (any_result:
;           Prims.squash (x w ==>
;               PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp w))
;           (any_result:
;           Prims.squash (x w ==>
;               PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp w)).
;           (forall (_:
;               Prims.squash (PulseCore.IndirectionTheorySep.star x
;                     PulseCore.IndirectionTheorySep.emp
;                     w)).
;               (* - Could not prove post-condition *)
;               PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp w /\
;               (forall (any_result: PulseCore.KnotInstantiation.premem).
;                   w == any_result ==>
;                   (forall (any_result:
;                       w':
;                       (PulseCore.KnotInstantiation.premem & PulseCore.KnotInstantiation.premem)
;                         { PulseCore.IndirectionTheorySep.disjoint_mem w'._1 w'._2 /\
;                           w == PulseCore.IndirectionTheorySep.join_premem w'._1 w'._2 /\ x w'._1 /\
;                           PulseCore.IndirectionTheorySep.emp w'._2 })
;                       (b: PulseCore.KnotInstantiation.premem)
;                       (b: PulseCore.KnotInstantiation.premem).
;                       any_result == (b, b) ==>
;                       (forall (b:
;                           Prims.squash (forall (p: PulseCore.KnotInstantiation.mem_pred).
;                                 PulseCore.IndirectionTheorySep.slprop_ok p ==
;                                 PulseCore.IndirectionTheorySep.slprop_ok' p))
;                           (any_result:
;                           Prims.squash (forall (p: PulseCore.KnotInstantiation.mem_pred).
;                                 PulseCore.IndirectionTheorySep.slprop_ok p ==
;                                 PulseCore.IndirectionTheorySep.slprop_ok' p))
;                           (pure_result: Prims.unit).
;                           (PulseCore.IndirectionTheorySep.mem_le b w <==>
;                             (exists (w3:
;                                 is1:
;                                 PulseCore.KnotInstantiation.premem
;                                   {PulseCore.IndirectionTheorySep.disjoint_mem b is1}).
;                                 PulseCore.IndirectionTheorySep.join_premem b w3 == w)) ==>
;                           x w)))) /\
;           (forall (any_result:
;               (
;                     _:
;                       Prims.squash (PulseCore.IndirectionTheorySep.star x
;                             PulseCore.IndirectionTheorySep.emp
;                             w)
;                   -> Prims.squash (x w)))
;               (any_result:
;               Prims.squash (PulseCore.IndirectionTheorySep.star x
;                     PulseCore.IndirectionTheorySep.emp
;                     w ==>
;                   x w)).
;               (PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp w ==> x w) ==>
;               (PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp w <==> x w))
;       )) /\
;   (forall (any_result:
;       (w: PulseCore.KnotInstantiation.premem
;           -> Prims.squash (PulseCore.IndirectionTheorySep.star x
;                   PulseCore.IndirectionTheorySep.emp
;                   w <==>
;                 x w)))
;       (any_result:
;       Prims.squash (PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp == x)).
;       PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp == x ==>
;       PulseCore.IndirectionTheorySep.star x PulseCore.IndirectionTheorySep.emp == x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_emp’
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
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
      (and
       ;; def=PulseCore.IndirectionTheorySep.fst(403,2-413,5); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 PulseCore.KnotInstantiation.premem)
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
          (and
           ;; def=PulseCore.IndirectionTheorySep.fst(404,4-413,5); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Prims.squash (ApplyTT @x0 @x1)))
              ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(404,43-408,5)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 PulseCore.IndirectionTheorySep.mem)
                  ;; def=PulseCore.IndirectionTheorySep.fst(405,10-405,26); use=PulseCore.IndirectionTheorySep.fst(405,10-405,26)
                  (= (PulseCore.IndirectionTheorySep.empty_for @x1) @x3))
                 ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(404,43-408,5)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 (Tm_refine_bc51b392c366c79d0c72d05a0be01dfb @x1))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(404,43-408,5)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 (Tm_refine_bc51b392c366c79d0c72d05a0be01dfb @x1))
                       ;; def=Prims.fst(409,29-409,97); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                       (and
                        ;; def=PulseCore.IndirectionTheorySep.fst(296,20-296,38); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                        (or
                         label_1
                         ;; def=PulseCore.IndirectionTheorySep.fst(296,20-296,38); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                         (Valid
                          ;; def=PulseCore.IndirectionTheorySep.fst(296,20-296,38); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                          (PulseCore.IndirectionTheorySep.disjoint_mem @x1 @x3)))
                        ;; def=PulseCore.IndirectionTheorySep.fst(296,42-296,64); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                        (or
                         label_2
                         ;; def=PulseCore.IndirectionTheorySep.fst(296,42-296,64); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                         (= @x1 (PulseCore.IndirectionTheorySep.join_premem @x1 @x3)))
                        ;; def=PulseCore.IndirectionTheorySep.fst(296,68-296,73); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                        (or
                         label_3
                         ;; def=PulseCore.IndirectionTheorySep.fst(296,68-296,73); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                         (Valid
                          ;; def=PulseCore.IndirectionTheorySep.fst(296,68-296,73); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                          (ApplyTT @x0 @x1)))
                        ;; def=PulseCore.IndirectionTheorySep.fst(296,77-296,82); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                        (or
                         label_4
                         ;; def=PulseCore.IndirectionTheorySep.fst(296,77-296,82); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                         (Valid
                          ;; def=PulseCore.IndirectionTheorySep.fst(296,77-296,82); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                          (ApplyTT (PulseCore.IndirectionTheorySep.emp Dummy_value) @x3)))
                        ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.unit)
                            ;; def=PulseCore.IndirectionTheorySep.fst(297,15-297,28); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                            (Valid
                             ;; def=PulseCore.IndirectionTheorySep.fst(297,15-297,28); use=PulseCore.IndirectionTheorySep.fst(407,6-407,17)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT PulseCore.IndirectionTheorySep.star_@tok @x0)
                               (PulseCore.IndirectionTheorySep.emp Dummy_value))
                              @x1)))
                           ;; def=PulseCore.IndirectionTheorySep.fst(404,22-404,34); use=PulseCore.IndirectionTheorySep.fst(407,6-407,30)
                           (or
                            label_5
                            ;; def=PulseCore.IndirectionTheorySep.fst(404,22-404,34); use=PulseCore.IndirectionTheorySep.fst(407,6-407,30)
                            (Valid
                             ;; def=PulseCore.IndirectionTheorySep.fst(404,22-404,34); use=PulseCore.IndirectionTheorySep.fst(407,6-407,30)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0)
                               (PulseCore.IndirectionTheorySep.emp Dummy_value))
                              @x1))))
                          :qid @query.6))))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))
           ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Tm_arrow_10e0dc008ed5b0e0bc1c308f6c3158b5 @x0 @x1))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 @x0 @x1))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 (Tm_refine_47ec07ba8fafe37c867fc3d28be90fe3 @x0 @x1))
                    ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
                    (and
                     ;; def=PulseCore.IndirectionTheorySep.fst(404,4-413,5); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType
                         @x5
                         (Prims.squash
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0)
                            (PulseCore.IndirectionTheorySep.emp Dummy_value))
                           @x1)))
                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
                        (and
                         ;; def=PulseCore.IndirectionTheorySep.fst(360,43-360,55); use=PulseCore.IndirectionTheorySep.fst(410,37-410,38)
                         (or
                          label_6
                          ;; def=PulseCore.IndirectionTheorySep.fst(360,43-360,55); use=PulseCore.IndirectionTheorySep.fst(410,37-410,38)
                          (Valid
                           ;; def=PulseCore.IndirectionTheorySep.fst(360,43-360,55); use=PulseCore.IndirectionTheorySep.fst(410,37-410,38)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0)
                             (PulseCore.IndirectionTheorySep.emp Dummy_value))
                            @x1)))
                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 PulseCore.KnotInstantiation.premem)
                             ;; def=PulseCore.IndirectionTheorySep.fst(360,31-403,35); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
                             (= @x1 @x6))
                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
                            (forall ((@x7 Term))
                             (! (implies
                               (HasType @x7 (Tm_refine_02cfccbbc36d8af087a878351ba19d9f @x1 @x0))
                               ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
                               (forall ((@x8 Term))
                                (! (implies
                                  (HasType @x8 PulseCore.KnotInstantiation.premem)
                                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType @x9 PulseCore.KnotInstantiation.premem)
                                      ;; def=PulseCore.IndirectionTheorySep.fst(410,11-410,17); use=PulseCore.IndirectionTheorySep.fst(410,11-410,17)
                                      (=
                                       @x7
                                       (FStar.Pervasives.Native.Mktuple2
                                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                                        PulseCore.KnotInstantiation.premem
                                        PulseCore.KnotInstantiation.premem
                                        @x8
                                        @x9)))
                                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
                                     (forall ((@x10 Term))
                                      (! (implies
                                        (HasType @x10 Tm_refine_f66c26341fa7ac9db575a1ab97c823a7)
                                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(409,43-413,5)
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (HasType @x11 Tm_refine_f66c26341fa7ac9db575a1ab97c823a7)
                                           ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(412,6-412,16)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType @x12 Prims.unit)
                                               ;; def=PulseCore.IndirectionTheorySep.fst(247,10-247,64); use=PulseCore.IndirectionTheorySep.fst(412,6-412,16)
                                               (iff
                                                ;; def=PulseCore.IndirectionTheorySep.fst(247,11-247,23); use=PulseCore.IndirectionTheorySep.fst(412,6-412,16)
                                                (Valid
                                                 ;; def=PulseCore.IndirectionTheorySep.fst(247,11-247,23); use=PulseCore.IndirectionTheorySep.fst(412,6-412,16)
                                                 (PulseCore.IndirectionTheorySep.mem_le @x8 @x1))
                                                ;; def=PulseCore.IndirectionTheorySep.fst(247,29-247,63); use=PulseCore.IndirectionTheorySep.fst(412,6-412,16)
                                                (exists ((@x13 Term))
                                                 (! (and
                                                   (HasType
                                                    @x13
                                                    (Tm_refine_d07d538e734ba6879316547ab36fe134 @x8))
                                                   ;; def=PulseCore.IndirectionTheorySep.fst(247,40-247,63); use=PulseCore.IndirectionTheorySep.fst(412,6-412,16)
                                                   (=
                                                    (PulseCore.IndirectionTheorySep.join_premem
                                                     @x8
                                                     @x13)
                                                    @x1))
                                                  :qid @query.18))))
                                              ;; def=PulseCore.IndirectionTheorySep.fst(409,31-409,34); use=PulseCore.IndirectionTheorySep.fst(412,6-412,21)
                                              (or
                                               label_7
                                               ;; def=PulseCore.IndirectionTheorySep.fst(409,31-409,34); use=PulseCore.IndirectionTheorySep.fst(412,6-412,21)
                                               (Valid
                                                ;; def=PulseCore.IndirectionTheorySep.fst(409,31-409,34); use=PulseCore.IndirectionTheorySep.fst(412,6-412,21)
                                                (ApplyTT @x0 @x1))))
                                             :qid @query.17)))
                                          :qid @query.16)))
                                       :qid @query.15)))
                                    :qid @query.14)))
                                 :qid @query.13)))
                              :qid @query.12)))
                           :qid @query.11))))
                       :qid @query.10))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 (Tm_arrow_3498dbae42c7ee1ed3cff4cdfc10afdc @x0 @x1))
                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(404,4-413,5)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Tm_refine_faa931b89e2ec84995962bd66300d38a @x0 @x1))
                            ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                            (implies
                             ;; def=PulseCore.IndirectionTheorySep.fst(409,14-409,26); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                             (Valid
                              ;; def=PulseCore.IndirectionTheorySep.fst(409,14-409,26); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0)
                                (PulseCore.IndirectionTheorySep.emp Dummy_value))
                               @x1))
                             ;; def=PulseCore.IndirectionTheorySep.fst(409,31-409,34); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                             (Valid
                              ;; def=PulseCore.IndirectionTheorySep.fst(409,31-409,34); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                              (ApplyTT @x0 @x1))))
                           ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                           (or
                            label_8
                            ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                            (iff
                             ;; def=PulseCore.KnotInstantiation.fsti(92,58-92,61); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                             (Valid
                              ;; def=PulseCore.KnotInstantiation.fsti(92,58-92,61); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0)
                                (PulseCore.IndirectionTheorySep.emp Dummy_value))
                               @x1))
                             ;; def=PulseCore.KnotInstantiation.fsti(92,67-92,70); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                             (Valid
                              ;; def=PulseCore.KnotInstantiation.fsti(92,67-92,70); use=PulseCore.IndirectionTheorySep.fst(409,4-413,5)
                              (ApplyTT @x0 @x1)))))
                          :qid @query.20)))
                       :qid @query.19))))
                   :qid @query.9)))
                :qid @query.8)))
             :qid @query.7))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (Tm_arrow_70aa1324d77f17ae30c7e674798414a2 @x0))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Tm_refine_65fb39a49d90c3daba19385632437439 @x0))
              ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(403,2-403,14)
              (=
               (PulseCore.IndirectionTheorySep.star
                @x0
                (PulseCore.IndirectionTheorySep.emp Dummy_value))
               @x0))
             ;; def=PulseCore.IndirectionTheorySep.fst(402,34-402,51); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
             (or
              label_9
              ;; def=PulseCore.IndirectionTheorySep.fst(402,34-402,51); use=PulseCore.IndirectionTheorySep.fst(403,2-413,5)
              (=
               (PulseCore.IndirectionTheorySep.star
                @x0
                (PulseCore.IndirectionTheorySep.emp Dummy_value))
               @x0)))
            :qid @query.22)))
         :qid @query.21))))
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

; QUERY ID: (PulseCore.IndirectionTheorySep.star_emp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 (Term Universe Term Term) Term)
; interpretation_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2
;;; Fact-ids: Name FStar.Pervasives.pure_bind_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=Prims.fst(335,38-335,57); use=FStar.Pervasives.fsti(197,2-197,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u2 @x3 @x4) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x4))
    :pattern ((ApplyTT (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2))
  :named interpretation_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Pervasives.pure_close_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=Prims.fst(381,28-381,49); use=FStar.Pervasives.fsti(212,2-212,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u0 @x2 @x3)))
     ;; def=Prims.fst(381,28-381,49); use=FStar.Pervasives.fsti(212,2-212,16)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=Prims.fst(381,43-381,49); use=FStar.Pervasives.fsti(212,2-212,16)
        (Valid
         ;; def=Prims.fst(381,43-381,49); use=FStar.Pervasives.fsti(212,2-212,16)
         (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_e435bbd583dd1d9a3bdc6769d75cb37f.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_e435bbd583dd1d9a3bdc6769d75cb37f))
  :named l_quant_interp_e435bbd583dd1d9a3bdc6769d75cb37f))
; typing_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2
;;; Fact-ids: Name FStar.Pervasives.pure_bind_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=Prims.fst(335,38-335,57); use=FStar.Pervasives.fsti(197,2-197,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2))
  :named typing_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; _: a -> slprop
(declare-fun Tm_arrow_ec3e994bdc546940e36859549984c665 (Term Universe) Term)
; kinding_Tm_arrow_ec3e994bdc546940e36859549984c665
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(415,15-415,16); use=PulseCore.IndirectionTheorySep.fst(415,5-415,16)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_ec3e994bdc546940e36859549984c665))
  :named kinding_Tm_arrow_ec3e994bdc546940e36859549984c665))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(415,15-415,16); use=PulseCore.IndirectionTheorySep.fst(415,5-415,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x2 @u3)))
    :qid PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_ec3e994bdc546940e36859549984c665))
  :named PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_ec3e994bdc546940e36859549984c665))
; interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(415,15-415,16); use=PulseCore.IndirectionTheorySep.fst(415,5-415,16)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(415,15-415,16); use=PulseCore.IndirectionTheorySep.fst(415,5-415,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) PulseCore.IndirectionTheorySep.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u2)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665))






; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(418,4-418,23); use=PulseCore.IndirectionTheorySep.fst(418,4-418,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u0 @x2 @x3)))
     ;; def=PulseCore.IndirectionTheorySep.fst(418,4-418,23); use=PulseCore.IndirectionTheorySep.fst(418,4-418,23)
     (exists ((@x4 Term))
      (! (and
        (HasType @x4 @x1)
        ;; def=PulseCore.IndirectionTheorySep.fst(418,18-418,23); use=PulseCore.IndirectionTheorySep.fst(418,18-418,23)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(418,18-418,23); use=PulseCore.IndirectionTheorySep.fst(418,18-418,23)
         (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_8971d191a27ec3f5860632d22361a71a.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_8971d191a27ec3f5860632d22361a71a))
  :named l_quant_interp_8971d191a27ec3f5860632d22361a71a))

(declare-fun Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e (Universe Term Term) Term)
; typing_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(418,4-418,23); use=PulseCore.IndirectionTheorySep.fst(418,4-418,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u0 @x1 @x2)
     Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
    :pattern ((Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u0 @x1 @x2))
    :qid typing_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e))
  :named typing_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e))
; interpretation_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(418,4-418,23); use=PulseCore.IndirectionTheorySep.fst(418,4-418,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u1 @x2 @x3) @x0)
     (Prims.l_Exists @u1 @x2 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x2 @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e))
  :named interpretation_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e))
; Encoding query formula : forall (a: Type) (f: (_: a -> PulseCore.IndirectionTheorySep.slprop)).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (forall (p: PulseCore.KnotInstantiation.mem_pred).
;           PulseCore.IndirectionTheorySep.slprop_ok p == PulseCore.IndirectionTheorySep.slprop_ok' p))
;     (any_result:
;     Prims.squash (forall (p: PulseCore.KnotInstantiation.mem_pred).
;           PulseCore.IndirectionTheorySep.slprop_ok p == PulseCore.IndirectionTheorySep.slprop_ok' p))
;   .
;     PulseCore.IndirectionTheorySep.slprop_ok (FStar.FunctionalExtensionality.on_domain PulseCore.KnotInstantiation.premem
;           (fun w -> exists (x: a). f x w))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_exists_Star’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 a)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheorySep.fst(416,2-418,23)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Tm_refine_f66c26341fa7ac9db575a1ab97c823a7)
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(416,2-418,23)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Tm_refine_f66c26341fa7ac9db575a1ab97c823a7)
            ;; def=PulseCore.IndirectionTheorySep.fst(107,26-107,37); use=PulseCore.IndirectionTheorySep.fst(417,2-418,23)
            (or
             label_1
             ;; def=PulseCore.IndirectionTheorySep.fst(107,26-107,37); use=PulseCore.IndirectionTheorySep.fst(417,2-418,23)
             (Valid
              ;; def=PulseCore.IndirectionTheorySep.fst(107,26-107,37); use=PulseCore.IndirectionTheorySep.fst(417,2-418,23)
              (PulseCore.IndirectionTheorySep.slprop_ok
               (FStar.FunctionalExtensionality.on_domain
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                U_zero
                PulseCore.KnotInstantiation.premem
                Tm_abs_489879e33d44f3d4936acefa7efa4b56
                (Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e a @x0 @x1))))))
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

; QUERY ID: (PulseCore.IndirectionTheorySep.op_exists_Star, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.IndirectionTheorySep.op_exists_Star (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.op_exists_Star@tok (Universe) Term)
(declare-fun Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e (Universe Term Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_ec3e994bdc546940e36859549984c665 (Term Universe) Term)
; f: (_: a -> slprop) -> slprop
(declare-fun Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc (Universe) Term)
; interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,44); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,34)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,44); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,34)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) PulseCore.IndirectionTheorySep.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u2)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665))
; interpretation_Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,54); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,34)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc @u1))
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,54); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,34)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x2 @u1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) PulseCore.IndirectionTheorySep.slprop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,54); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,34)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc @u1)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc))
; Equation for PulseCore.IndirectionTheorySep.op_exists_Star
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(415,5-415,12); use=PulseCore.IndirectionTheorySep.fst(415,5-415,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      U_zero
      PulseCore.KnotInstantiation.premem
      Tm_abs_489879e33d44f3d4936acefa7efa4b56
      (Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u0 @x1 @x2)))
    :pattern ((PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2))
    :qid equation_PulseCore.IndirectionTheorySep.op_exists_Star))
  :named equation_PulseCore.IndirectionTheorySep.op_exists_Star))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(415,5-415,12); use=PulseCore.IndirectionTheorySep.fst(415,5-415,12)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheorySep.op_exists_Star@tok @u0)
     (Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc @u0))
    :pattern ((PulseCore.IndirectionTheorySep.op_exists_Star@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.op_exists_Star))
  :named function_token_typing_PulseCore.IndirectionTheorySep.op_exists_Star))
; interpretation_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(418,4-418,23); use=PulseCore.IndirectionTheorySep.fst(418,4-418,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u1 @x2 @x3) @x0)
     (Prims.l_Exists @u1 @x2 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x2 @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e))
  :named interpretation_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e))
; kinding_Tm_arrow_ec3e994bdc546940e36859549984c665
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,44); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,34)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_ec3e994bdc546940e36859549984c665))
  :named kinding_Tm_arrow_ec3e994bdc546940e36859549984c665))
; kinding_Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,54); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,34)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc @u0)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc @u0)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)))))
    :qid kinding_Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc))
  :named kinding_Tm_arrow_fc76f49116d6d4aba41c85a56ea47edc))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(418,4-418,23); use=PulseCore.IndirectionTheorySep.fst(418,4-418,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u0 @x2 @x3)))
     ;; def=PulseCore.IndirectionTheorySep.fst(418,4-418,23); use=PulseCore.IndirectionTheorySep.fst(418,4-418,23)
     (exists ((@x4 Term))
      (! (and
        (HasType @x4 @x1)
        ;; def=PulseCore.IndirectionTheorySep.fst(418,18-418,23); use=PulseCore.IndirectionTheorySep.fst(418,18-418,23)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fst(418,18-418,23); use=PulseCore.IndirectionTheorySep.fst(418,18-418,23)
         (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_8971d191a27ec3f5860632d22361a71a.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_8971d191a27ec3f5860632d22361a71a))
  :named l_quant_interp_8971d191a27ec3f5860632d22361a71a))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(415,5-415,12); use=PulseCore.IndirectionTheorySep.fst(415,5-415,12)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheorySep.fst(415,5-415,12); use=PulseCore.IndirectionTheorySep.fst(415,5-415,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.IndirectionTheorySep.op_exists_Star@tok @u0) @x1) @x2)
       (PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.IndirectionTheorySep.op_exists_Star@tok @u0) @x1) @x2))
      :pattern ((PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.IndirectionTheorySep.op_exists_Star.1))
    :pattern ((PulseCore.IndirectionTheorySep.op_exists_Star@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.op_exists_Star))
  :named token_correspondence_PulseCore.IndirectionTheorySep.op_exists_Star))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(415,5-415,12); use=PulseCore.IndirectionTheorySep.fst(415,5-415,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u0)))
     (HasType
      (PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2)
      PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2))
    :qid typing_PulseCore.IndirectionTheorySep.op_exists_Star))
  :named typing_PulseCore.IndirectionTheorySep.op_exists_Star))
; typing_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(418,4-418,23); use=PulseCore.IndirectionTheorySep.fst(418,4-418,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u0 @x1 @x2)
     Tm_arrow_df3cb7230d47a871982f8bfcf0ec9d03)
    :pattern ((Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e @u0 @x1 @x2))
    :qid typing_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e))
  :named typing_Tm_abs_3d5c000d6a45802ab635f1b657cb4a0e))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheorySep.op_exists_Star@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2))
    :qid @kick_partial_app_87b8b8790e254de4faff35e5abcecedd))
  :named @kick_partial_app_87b8b8790e254de4faff35e5abcecedd))



(declare-fun Tm_refine_0b1365997fc134c44adaac918e2a8433 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_0b1365997fc134c44adaac918e2a8433 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0b1365997fc134c44adaac918e2a8433 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0b1365997fc134c44adaac918e2a8433))
  :named refinement_kinding_Tm_refine_0b1365997fc134c44adaac918e2a8433))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0b1365997fc134c44adaac918e2a8433 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
      (iff
       ;; def=PulseCore.KnotInstantiation.fsti(92,58-92,61); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
       (Valid
        ;; def=PulseCore.KnotInstantiation.fsti(92,58-92,61); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.IndirectionTheorySep.op_exists_Star@tok @u2) @x3) @x4)
         @x5))
       ;; def=PulseCore.KnotInstantiation.fsti(92,67-92,70); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
       (Valid
        ;; def=PulseCore.KnotInstantiation.fsti(92,67-92,70); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.IndirectionTheorySep.op_exists_Star@tok @u2) @x3) @x6)
         @x5)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0b1365997fc134c44adaac918e2a8433 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0b1365997fc134c44adaac918e2a8433))
  :named refinement_interpretation_Tm_refine_0b1365997fc134c44adaac918e2a8433))
; haseq for Tm_refine_0b1365997fc134c44adaac918e2a8433
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0b1365997fc134c44adaac918e2a8433 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0b1365997fc134c44adaac918e2a8433 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0b1365997fc134c44adaac918e2a8433))
  :named haseqTm_refine_0b1365997fc134c44adaac918e2a8433))
; w: premem -> squash ((exists . w) <==> (exists . w))
(declare-fun Tm_arrow_139149a725190112af29b28020a614e3 (Universe Term Term Term) Term)
; kinding_Tm_arrow_139149a725190112af29b28020a614e3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,40-92,71); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_139149a725190112af29b28020a614e3 @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_139149a725190112af29b28020a614e3 @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_139149a725190112af29b28020a614e3))
  :named kinding_Tm_arrow_139149a725190112af29b28020a614e3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,40-92,71); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_139149a725190112af29b28020a614e3 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_139149a725190112af29b28020a614e3 @u2 @x3 @x4 @x5)))
    :qid PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_139149a725190112af29b28020a614e3))
  :named PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_139149a725190112af29b28020a614e3))
; interpretation_Tm_arrow_139149a725190112af29b28020a614e3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,40-92,71); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_139149a725190112af29b28020a614e3 @u1 @x2 @x3 @x4))
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(92,40-92,71); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 PulseCore.KnotInstantiation.premem)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_0b1365997fc134c44adaac918e2a8433 @u1 @x2 @x3 @x5 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_139149a725190112af29b28020a614e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_139149a725190112af29b28020a614e3 @u1 @x2 @x3 @x4)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_139149a725190112af29b28020a614e3))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_139149a725190112af29b28020a614e3))
(declare-fun Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9))
  :named refinement_kinding_Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
      (=
       (PulseCore.IndirectionTheorySep.op_exists_Star @u2 @x3 @x4)
       (PulseCore.IndirectionTheorySep.op_exists_Star @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9))
  :named refinement_interpretation_Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9))
; haseq for Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(92,83-92,91); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2fe6ce9ad95f3c31e479f65b206987b9))
  :named haseqTm_refine_2fe6ce9ad95f3c31e479f65b206987b9))

; _: a -> Type
(declare-fun Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 (Term Universe) Term)
; kinding_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(420,15-420,16); use=PulseCore.IndirectionTheorySep.fst(420,15-421,64)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u1))))
    :qid kinding_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6))
  :named kinding_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(420,15-420,16); use=PulseCore.IndirectionTheorySep.fst(420,15-421,64)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x2 @u3)))
    :qid PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6))
  :named PulseCore.IndirectionTheorySep_pre_typing_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6))
; interpretation_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fst(420,15-420,16); use=PulseCore.IndirectionTheorySep.fst(420,15-421,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheorySep.fst(420,15-420,16); use=PulseCore.IndirectionTheorySep.fst(420,15-421,64)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x1 @u2)))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6))
(declare-fun Tm_abs_b0c956a4b32632d58aa7000a104e4b05 (Term Universe) Term)
; typing_Tm_abs_b0c956a4b32632d58aa7000a104e4b05
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(62,41-62,47); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_b0c956a4b32632d58aa7000a104e4b05 @x0 @u1)
     (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x0 @u1))
    :pattern ((Tm_abs_b0c956a4b32632d58aa7000a104e4b05 @x0 @u1))
    :qid typing_Tm_abs_b0c956a4b32632d58aa7000a104e4b05))
  :named typing_Tm_abs_b0c956a4b32632d58aa7000a104e4b05))
; interpretation_Tm_abs_b0c956a4b32632d58aa7000a104e4b05
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(62,41-62,47); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (=
     (ApplyTT (Tm_abs_b0c956a4b32632d58aa7000a104e4b05 @x1 @u2) @x0)
     PulseCore.IndirectionTheorySep.slprop)
    :pattern ((ApplyTT (Tm_abs_b0c956a4b32632d58aa7000a104e4b05 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_b0c956a4b32632d58aa7000a104e4b05))
  :named interpretation_Tm_abs_b0c956a4b32632d58aa7000a104e4b05))
; Encoding query formula : forall (a: Type)
;   (p: (_: a -> PulseCore.IndirectionTheorySep.slprop))
;   (q: (_: a -> PulseCore.IndirectionTheorySep.slprop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.FunctionalExtensionality.feq p q /\
;     (forall (pure_result: Prims.unit). (exists . p) == (exists . q) ==> p pure_result) ==>
;     (forall (_: PulseCore.KnotInstantiation.premem).
;         (* - Could not prove post-condition *) (exists . _) <==> (exists . _)) /\
;     (forall (any_result:
;         (w: PulseCore.KnotInstantiation.premem -> Prims.squash ((exists . w) <==> (exists . w))))
;         (any_result: Prims.squash ((exists . p) == (exists . q)))
;         (any_result: Prims.squash ((exists . p) == (exists . q))).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exists_ext’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 a))
       (HasType @x2 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.IndirectionTheorySep.fsti(64,12-64,21); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
          (Valid
           ;; def=PulseCore.IndirectionTheorySep.fsti(64,12-64,21); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
           (FStar.FunctionalExtensionality.feq
            a
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            @x0
            (Tm_abs_b0c956a4b32632d58aa7000a104e4b05 @x0 a)
            @x1
            @x2))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.IndirectionTheorySep.fsti(65,11-65,47); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
              (or
               label_2
               ;; def=PulseCore.IndirectionTheorySep.fsti(65,11-65,47); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
               (=
                (PulseCore.IndirectionTheorySep.op_exists_Star a @x0 @x1)
                (PulseCore.IndirectionTheorySep.op_exists_Star a @x0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
         (and
          ;; def=PulseCore.IndirectionTheorySep.fst(421,2-421,64); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 PulseCore.KnotInstantiation.premem)
             ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(421,62-421,64)
             (or
              label_3
              ;; def=PulseCore.KnotInstantiation.fsti(92,57-92,71); use=PulseCore.IndirectionTheorySep.fst(421,62-421,64)
              (iff
               ;; def=PulseCore.KnotInstantiation.fsti(92,58-92,61); use=PulseCore.IndirectionTheorySep.fst(421,62-421,64)
               (Valid
                ;; def=PulseCore.KnotInstantiation.fsti(92,58-92,61); use=PulseCore.IndirectionTheorySep.fst(421,62-421,64)
                (ApplyTT
                 (ApplyTT (ApplyTT (PulseCore.IndirectionTheorySep.op_exists_Star@tok a) @x0) @x1)
                 @x4))
               ;; def=PulseCore.KnotInstantiation.fsti(92,67-92,70); use=PulseCore.IndirectionTheorySep.fst(421,62-421,64)
               (Valid
                ;; def=PulseCore.KnotInstantiation.fsti(92,67-92,70); use=PulseCore.IndirectionTheorySep.fst(421,62-421,64)
                (ApplyTT
                 (ApplyTT (ApplyTT (PulseCore.IndirectionTheorySep.op_exists_Star@tok a) @x0) @x2)
                 @x4)))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_arrow_139149a725190112af29b28020a614e3 a @x0 @x1 @x2))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 a @x0 @x1 @x2))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 (Tm_refine_2fe6ce9ad95f3c31e479f65b206987b9 a @x0 @x1 @x2))
                   ;; def=Prims.fst(419,90-419,102); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=PulseCore.IndirectionTheorySep.fst(421,2-421,64)
                    (ApplyTT @x3 @x6)))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4))))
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

; QUERY ID: (PulseCore.IndirectionTheorySep.exists_ext, 1)
; STATUS: unsat
