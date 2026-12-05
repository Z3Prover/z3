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
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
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
(declare-fun Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_404853dcb488496ddc71066f94b34500 (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a (Term) Term)
(declare-fun Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_9c12ea1d64ed193aa0b548c84e1c8d38 (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.loc (Term) Term)
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.stt_div (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Core.timeless_slprop () Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun Pulse.Lib.Loc.process_of (Term) Term)
(declare-fun Pulse.Lib.Raise.raisable (Universe Universe) Term)
(declare-fun Pulse.Lib.Raise.raisable_inst (Universe Universe) Term)
(declare-fun Pulse.Lib.Raise.raise_t (Universe Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.disjoint_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.join_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.HoareStateMonad.ens_t (Universe Universe Term Term) Term)
(declare-fun PulseCore.HoareStateMonad.req_t (Universe Term) Term)
(declare-fun PulseCore.HoareStateMonad.st (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.affine_prop (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.budget (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.budget@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.credits (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.current_loc (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.disjoint (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.emp (Dummy_sort) Term)
(declare-fun PulseCore.IndirectionTheorySep.full_mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.hogs_invariant (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.implies (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.inames () Term)
(declare-fun PulseCore.IndirectionTheorySep.interp (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.interp@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.iref () Term)
(declare-fun PulseCore.IndirectionTheorySep.is_full (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.join (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.later (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.level (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.loc (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_invariant (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_invariant@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.on (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop () Term)
(declare-fun PulseCore.IndirectionTheorySep.star (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem_of (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics._eq () Term)
(declare-fun PulseCore.InstantiatedSemantics.emp (Dummy_sort) Term)
(declare-fun PulseCore.InstantiatedSemantics.laws (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.lower (Universe Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.op_Star_Star (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop () Term)
(declare-fun PulseCore.InstantiatedSemantics.state (Dummy_sort) Term)
(declare-fun PulseCore.InstantiatedSemantics.state0 (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.stt (Universe Term Term Term) Term)
(declare-fun PulseCore.MemoryAlt.full_mem_pred (Universe Term) Term)
(declare-fun PulseCore.MemoryAlt.mem (Universe) Term)
; Constructor
(declare-fun PulseCore.Semantics.Act (Universe Universe Universe Term Term Term Term Term Term) Term)
; Constructor base
(declare-fun PulseCore.Semantics.Act@base (Universe Universe Universe Term Term Term Term Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Act_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Act_@1 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Act_@2 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Act_@a (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Act_@b (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Act_@f (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Act_@k (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Act_@post (Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.Mkaction (Universe Universe Term Term Term Term Term) Term)
; Constructor base
(declare-fun PulseCore.Semantics.Mkaction@base (Universe Universe Term Term Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkaction_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Mkaction_@1 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Mkaction_@post (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkaction_@pre (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkaction_@step (Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.Mkstate (Universe Term Term Term Term Term Term Term Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@budget (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@emp (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@interp (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@invariant (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@laws (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@pred (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@s (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Mkstate_@star (Term) Term)
; Constructor
(declare-fun
 PulseCore.Semantics.Par
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; Constructor base
(declare-fun
 PulseCore.Semantics.Par@base
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun PulseCore.Semantics.Par_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Par_@1 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Par_@2 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Par_@a (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Par_@k (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Par_@m0 (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Par_@post (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Par_@pre (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Par_@pre0 (Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.Ret (Universe Universe Universe Term Term Term Term) Term)
; Constructor base
(declare-fun PulseCore.Semantics.Ret@base (Universe Universe Universe Term Term Term) Term)
; data constructor proxy: PulseCore.Semantics.Ret
(declare-fun PulseCore.Semantics.Ret@tok (Universe Universe Universe) Term)
; Projector
(declare-fun PulseCore.Semantics.Ret_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Ret_@1 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Ret_@2 (Term) Universe)
; Projector
(declare-fun PulseCore.Semantics.Ret_@a (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Ret_@post (Term) Term)
; Projector
(declare-fun PulseCore.Semantics.Ret_@x (Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkaction__item__pre (Universe Universe Term Term Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__budget (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__budget@tok (Universe) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__emp (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__interp (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__interp@tok (Universe) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__invariant (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__invariant@tok (Universe) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__pred (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__s (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__star (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__star@tok (Universe) Term)
; Constructor
(declare-fun PulseCore.Semantics.action (Universe Universe Term Term) Term)
; token
(declare-fun PulseCore.Semantics.action@tok (Universe Universe) Term)
(declare-fun PulseCore.Semantics.as_post (Universe Universe Term Term Term) Term)
(declare-fun PulseCore.Semantics.associative (Universe Term Term) Term)
(declare-fun PulseCore.Semantics.commutative (Universe Term Term) Term)
(declare-fun PulseCore.Semantics.is_unit (Universe Term Term Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.m (Universe Universe Universe Term Term Term Term) Term)
; token
(declare-fun PulseCore.Semantics.m@tok (Universe Universe Universe) Term)
(declare-fun PulseCore.Semantics.post (Universe Universe Term Term) Term)
(declare-fun PulseCore.Semantics.st_sep (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.Semantics.st_sep_aux (Universe Universe Term Term Term Term Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.state (Universe) Term)
(declare-fun Tm_abs_05431aabec0e0df0542bb859ffa7b48e (Term Universe Term Term) Term)
(declare-fun Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 (Term Universe Term) Term)
(declare-fun Tm_abs_3aa8170202737e077365ca2786b84e2b (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_403f7ffa43db7afe882f75e016abc4cd (Term) Term)
(declare-fun Tm_abs_439291eb40d9ce9b18b4447b3a42943d (Term Universe Term Universe Term Term) Term)
(declare-fun Tm_abs_51d6c4fee5631aa69706cd69108fea55 (Term Universe Term Term) Term)
(declare-fun Tm_abs_5d661bc29de5f662578799836804c095 (Term Universe) Term)
(declare-fun Tm_abs_6f638d66e8e936f7df8061da26416397 (Term Universe Term) Term)
(declare-fun Tm_abs_707120434cfb363106752296fc3ff3b9 (Term Universe Term Term) Term)
(declare-fun Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c (Term Term) Term)
(declare-fun Tm_abs_98d2b5c72d6e9d2a217f21298096b281 (Term Universe Universe Term) Term)
(declare-fun Tm_abs_9d6e553e83c4aa6e53b943eb9151e741 (Term Universe Term Universe Term) Term)
(declare-fun Tm_abs_a203691f351850021469775afca4b410 (Universe Term Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_e97c535ebdea66bb674cbae04d3b7e10 (Universe Term Term Universe Term Term) Term)
; s0: st.s -> Prims.prop
(declare-fun Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe (Universe Term) Term)
; projectee: state -> _: projectee.s -> Prims.GTot Prims.int
(declare-fun Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304 (Universe) Term)
; _: a -> ens_t s b
(declare-fun
 Tm_arrow_188e938e0b17c6ab4b011bd2241afc94
 (Term Universe Universe Term Term Universe)
 Term)
; s0: st.s -> x: a -> s1: st.s -> Prims.prop
(declare-fun Tm_arrow_21908728c1fd98e833474c735f756707 (Universe Term Term Universe) Term)
; _: a -> st.pred
(declare-fun Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 (Term Universe Term Universe) Term)
; p: slprop -> q: (_: mem -> Prims.prop){affine_prop q}
(declare-fun Tm_arrow_34cb5875502fd2b42a35436e470846cd () Term)
; _: projectee.s -> projectee.pred
(declare-fun Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 (Universe Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: pred -> _: s -> Prims.prop
(declare-fun Tm_arrow_5c714bbec93ad99947468818d591a732 (Term Term Universe) Term)
; projectee: state -> _: projectee.pred -> _: projectee.pred -> projectee.pred
(declare-fun Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 (Universe) Term)
; _: s -> pred
(declare-fun Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 (Term Term Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a -> req_t s
(declare-fun Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 (Term Universe Term Universe) Term)
; frame: st.pred -> st_sep st a (st.star pre frame) (fun x -> st.star (post x) frame)
(declare-fun Tm_arrow_9867f554613998bda643e2841f361941 (Universe Term Universe Term Term Term) Term)
; p: slprop -> q: slprop -> slprop
(declare-fun Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1 () Term)
; x: a -> m a (post x) post
(declare-fun Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845 (Universe Universe Universe) Term)
; projectee: state -> _: projectee.s -> projectee.pred
(declare-fun Tm_arrow_c48d805f0915885b4c0ef6025e6951f4 (Universe) Term)
; ex: inames -> i: mem -> slprop
(declare-fun Tm_arrow_cbb7ab7206853b2746a1685d10f384e1 () Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: s -> _: a -> _: s -> Prims.prop
(declare-fun Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d (Term Term Universe Universe) Term)
; projectee: state -> _: projectee.pred -> _: projectee.s -> Prims.prop
(declare-fun Tm_arrow_e78bfade9df6e59c144e6e6bc407b653 (Universe) Term)
; s0: s{pre s0} -> res: (a & s){post s0 res._1 res._2}
(declare-fun Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 (Universe Term Term Universe Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_ec3e994bdc546940e36859549984c665 (Term Universe) Term)
; m: mem -> Prims.prop
(declare-fun Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca () Term)
; _: projectee.pred -> _: projectee.pred -> projectee.pred
(declare-fun Tm_arrow_f07461e28a890c2e4de09153f332cd5b (Universe Term) Term)
; _: projectee.pred -> _: projectee.s -> Prims.prop
(declare-fun Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a (Universe Term) Term)
; _: a -> Type
(declare-fun Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 (Term Universe) Term)
; _: unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
; m: mem -> Prims.GTot Prims.int
(declare-fun Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129 () Term)
; _: s -> Prims.GTot Prims.int
(declare-fun Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd (Term Universe) Term)
; _: projectee.s -> Prims.GTot Prims.int
(declare-fun Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 (Universe Term) Term)
(declare-fun
 Tm_refine_0d9045a140507851cf3260e4f727453c
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 (Universe Term) Term)
(declare-fun Tm_refine_2da9f3b347459b65d2b2b88958ad0770 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_4871a9f243c2b399e673c52f0c177140 () Term)
(declare-fun Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e () Term)
(declare-fun Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664 () Term)
(declare-fun Tm_refine_76f79c571fd1c6934619552678badbcf () Term)
(declare-fun Tm_refine_871d4c483a400b90d0aaa19c61422280 () Term)
(declare-fun Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 (Term) Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_bf59097bad3926d435ba6fbc6b23dd50 () Term)
(declare-fun Tm_refine_bfee3778b686fcf14598957384df16da (Term Term) Term)
(declare-fun Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 (Universe Universe) Term)
(declare-fun Tm_refine_f75e9821ae38e795e83d7c021c9ff31c (Universe Term) Term)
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
(define-fun is-PulseCore.Semantics.Act ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 299)
  (exists ((@x0 Term))
   (! (=
     __@x0
     (PulseCore.Semantics.Act
      (PulseCore.Semantics.Act_@0 __@x0)
      (PulseCore.Semantics.Act_@1 __@x0)
      (PulseCore.Semantics.Act_@2 __@x0)
      @x0
      (PulseCore.Semantics.Act_@a __@x0)
      (PulseCore.Semantics.Act_@post __@x0)
      (PulseCore.Semantics.Act_@b __@x0)
      (PulseCore.Semantics.Act_@f __@x0)
      (PulseCore.Semantics.Act_@k __@x0)))
    :qid is-PulseCore.Semantics.Act))))
; Discriminator definition
(define-fun is-PulseCore.Semantics.Mkaction ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 252)
  (exists ((@x0 Term) (@x1 Term))
   (! (=
     __@x0
     (PulseCore.Semantics.Mkaction
      (PulseCore.Semantics.Mkaction_@0 __@x0)
      (PulseCore.Semantics.Mkaction_@1 __@x0)
      @x0
      @x1
      (PulseCore.Semantics.Mkaction_@pre __@x0)
      (PulseCore.Semantics.Mkaction_@post __@x0)
      (PulseCore.Semantics.Mkaction_@step __@x0)))
    :qid is-PulseCore.Semantics.Mkaction))))
; Discriminator definition
(define-fun is-PulseCore.Semantics.Mkstate ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 152)
  (=
   __@x0
   (PulseCore.Semantics.Mkstate
    (PulseCore.Semantics.Mkstate_@0 __@x0)
    (PulseCore.Semantics.Mkstate_@s __@x0)
    (PulseCore.Semantics.Mkstate_@budget __@x0)
    (PulseCore.Semantics.Mkstate_@pred __@x0)
    (PulseCore.Semantics.Mkstate_@emp __@x0)
    (PulseCore.Semantics.Mkstate_@star __@x0)
    (PulseCore.Semantics.Mkstate_@interp __@x0)
    (PulseCore.Semantics.Mkstate_@invariant __@x0)
    (PulseCore.Semantics.Mkstate_@laws __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.Semantics.Par ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 311)
  (exists ((@x0 Term))
   (! (=
     __@x0
     (PulseCore.Semantics.Par
      (PulseCore.Semantics.Par_@0 __@x0)
      (PulseCore.Semantics.Par_@1 __@x0)
      (PulseCore.Semantics.Par_@2 __@x0)
      @x0
      (PulseCore.Semantics.Par_@pre0 __@x0)
      (PulseCore.Semantics.Par_@m0 __@x0)
      (PulseCore.Semantics.Par_@a __@x0)
      (PulseCore.Semantics.Par_@pre __@x0)
      (PulseCore.Semantics.Par_@post __@x0)
      (PulseCore.Semantics.Par_@k __@x0)))
    :qid is-PulseCore.Semantics.Par))))
; Discriminator definition
(define-fun is-PulseCore.Semantics.Ret ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 287)
  (exists ((@x0 Term))
   (! (=
     __@x0
     (PulseCore.Semantics.Ret
      (PulseCore.Semantics.Ret_@0 __@x0)
      (PulseCore.Semantics.Ret_@1 __@x0)
      (PulseCore.Semantics.Ret_@2 __@x0)
      @x0
      (PulseCore.Semantics.Ret_@a __@x0)
      (PulseCore.Semantics.Ret_@post __@x0)
      (PulseCore.Semantics.Ret_@x __@x0)))
    :qid is-PulseCore.Semantics.Ret))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.act; Namespace PulseCore.Semantics
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.Semantics.Ret@tok @u0 @u1 @u2) @x3) @x4) @x5)
      @x6))
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid @kick_partial_app_062b40e5b2d9446bfa6b9860504b92cc))
  :named @kick_partial_app_062b40e5b2d9446bfa6b9860504b92cc))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
    :qid @kick_partial_app_27701dcbc76ed4d51c139ec6fcd2e24b))
  :named @kick_partial_app_27701dcbc76ed4d51c139ec6fcd2e24b))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.interp@tok))
  :named @kick_partial_app_27e083c839d0e0ee5fb74d6751e1da14))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.step; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__invariant@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1))
    :qid @kick_partial_app_38d2a1f52e936b46eed6b45e2a0ecd1d))
  :named @kick_partial_app_38d2a1f52e936b46eed6b45e2a0ecd1d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.raise_action; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1))
    :qid @kick_partial_app_3e52051bd566c2e073768e4e26b4e1a3))
  :named @kick_partial_app_3e52051bd566c2e073768e4e26b4e1a3))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.raise_action; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__invariant@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1))
    :qid @kick_partial_app_48849d3c28ce390d0e714d9688e086bc))
  :named @kick_partial_app_48849d3c28ce390d0e714d9688e086bc))
; kick_partial_app
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.state0; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.budget@tok))
  :named @kick_partial_app_48f222c13cf5147b3a5d51c14337d0a4))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.step; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1))
    :qid @kick_partial_app_62c10f4ac01f1ace70a6b8034dba632a))
  :named @kick_partial_app_62c10f4ac01f1ace70a6b8034dba632a))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1))
    :qid @kick_partial_app_684a7b77e4d04e10a87d1575663f3168))
  :named @kick_partial_app_684a7b77e4d04e10a87d1575663f3168))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.step; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1))
    :qid @kick_partial_app_783c7ef0a777e0c3d40991d00c82ebd0))
  :named @kick_partial_app_783c7ef0a777e0c3d40991d00c82ebd0))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.pnst_sep; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
    :qid @kick_partial_app_78fee54959906da55076ff0d6ecc641d))
  :named @kick_partial_app_78fee54959906da55076ff0d6ecc641d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.frame_action; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
    :qid @kick_partial_app_7ac9c81da832f90afb8bd07f99ea1377))
  :named @kick_partial_app_7ac9c81da832f90afb8bd07f99ea1377))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.star@tok))
  :named @kick_partial_app_84c4af0df15e876c9ac5c75e0cdd3305))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.raise_action; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1))
    :qid @kick_partial_app_99a92fbb06d252a3fe99ae15bef939bc))
  :named @kick_partial_app_99a92fbb06d252a3fe99ae15bef939bc))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.pnst_sep; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1))
    :qid @kick_partial_app_9f08ab888378cba39e7569d1c99af114))
  :named @kick_partial_app_9f08ab888378cba39e7569d1c99af114))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.pnst_sep; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__invariant@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1))
    :qid @kick_partial_app_b2c688aee22e9f9f5185613ac86010d1))
  :named @kick_partial_app_b2c688aee22e9f9f5185613ac86010d1))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.step; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
    :qid @kick_partial_app_c1ca6ca32ea4049e047101108e42ce51))
  :named @kick_partial_app_c1ca6ca32ea4049e047101108e42ce51))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1))
    :qid @kick_partial_app_c28f554857658905a9cd033e7abe32ec))
  :named @kick_partial_app_c28f554857658905a9cd033e7abe32ec))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
    :qid @kick_partial_app_c8a8caecb896436249a402f8b5ea1a4e))
  :named @kick_partial_app_c8a8caecb896436249a402f8b5ea1a4e))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.pnst_sep; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1))
    :qid @kick_partial_app_dfae08672bb05dbfc727ad0067206875))
  :named @kick_partial_app_dfae08672bb05dbfc727ad0067206875))
; kick_partial_app
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.state0; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.mem_invariant@tok))
  :named @kick_partial_app_ec44c89be473627e3c723477333821da))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Semantics.raise_action; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1)
     (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0) @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
    :qid @kick_partial_app_f0f2eb64f1203cccc411c5670028b5cd))
  :named @kick_partial_app_f0f2eb64f1203cccc411c5670028b5cd))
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
; interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2))
     (and
      ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
; interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.rewrite_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(185,14-185,18); use=Pulse.Lib.Core.fst(185,4-185,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
     (and
      ;; def=Pulse.Lib.Core.fst(185,14-185,18); use=Pulse.Lib.Core.fst(185,4-185,13)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x1 @x2 @u3 @u4))
     (and
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2) (HasType @x7 @x1))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.2))
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x1 @x2 @u3 @u4)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
; interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u1 @x2 @x3 @u4 @x5 @x6))
     (and
      ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u4 @u1 @x5 @x7 @x6 @x3)))
        :pattern ((ApplyTT @x0 @x7))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u1 @x2 @x3 @u4 @x5 @x6)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
; interpretation_Tm_arrow_34cb5875502fd2b42a35436e470846cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,14-99,58); use=PulseCore.IndirectionTheorySep.fsti(99,14-99,58)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_34cb5875502fd2b42a35436e470846cd)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(99,14-99,58); use=PulseCore.IndirectionTheorySep.fsti(99,14-99,58)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
         (HasType (ApplyTT @x0 @x1) Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_34cb5875502fd2b42a35436e470846cd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_34cb5875502fd2b42a35436e470846cd))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_34cb5875502fd2b42a35436e470846cd))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_34cb5875502fd2b42a35436e470846cd))
; interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fsti(60,14-60,30)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fsti(60,14-60,30)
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
      ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fsti(60,14-60,30)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.IndirectionTheorySep.slprop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
; interpretation_Tm_arrow_cbb7ab7206853b2746a1685d10f384e1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_invariant; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(289,23-289,47); use=PulseCore.IndirectionTheorySep.fsti(289,23-289,47)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_cbb7ab7206853b2746a1685d10f384e1)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(289,23-289,47); use=PulseCore.IndirectionTheorySep.fsti(289,23-289,47)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.IndirectionTheorySep.inames)
          (HasType @x2 PulseCore.IndirectionTheorySep.mem))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) PulseCore.IndirectionTheorySep.slprop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_cbb7ab7206853b2746a1685d10f384e1.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheorySep.fsti(289,23-289,47); use=PulseCore.IndirectionTheorySep.fsti(289,23-289,47)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.IndirectionTheorySep.inames) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_cbb7ab7206853b2746a1685d10f384e1.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_cbb7ab7206853b2746a1685d10f384e1))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_cbb7ab7206853b2746a1685d10f384e1))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_cbb7ab7206853b2746a1685d10f384e1))
; interpretation_Tm_arrow_ec3e994bdc546940e36859549984c665
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,44); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,44); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,44)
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
; interpretation_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.is_full; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(53,15-54,6); use=PulseCore.IndirectionTheorySep.fsti(53,15-54,6)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(53,15-54,6); use=PulseCore.IndirectionTheorySep.fsti(53,15-54,6)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.IndirectionTheorySep.mem)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
; interpretation_Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.budget; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(31,15-31,30); use=PulseCore.IndirectionTheorySep.fsti(31,15-31,30)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129)
     ;; def=PulseCore.IndirectionTheorySep.fsti(31,15-31,30); use=PulseCore.IndirectionTheorySep.fsti(31,15-31,30)
     (forall ((@x1 Term))
      (! (implies
        (HasType @x1 PulseCore.IndirectionTheorySep.mem)
        (HasType (ApplyTT @x0 @x1) Prims.int))
       :pattern ((ApplyTT @x0 @x1))
       :qid
        PulseCore.IndirectionTheorySep_interpretation_Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129))
    :qid
     PulseCore.IndirectionTheorySep_interpretation_Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129))
  :named
   PulseCore.IndirectionTheorySep_interpretation_Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129))
; interpretation_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.stt; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(85,9-85,10); use=PulseCore.InstantiatedSemantics.fst(89,36-89,51)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x1 @u2))
     (and
      ;; def=PulseCore.InstantiatedSemantics.fst(85,9-85,10); use=PulseCore.InstantiatedSemantics.fst(89,36-89,51)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x1 @u2)))
    :qid PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6))
  :named PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6))
; interpretation_Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(79,9-79,15); use=PulseCore.Semantics.fst(79,5-79,7)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe @u1 @x2))
     (and
      ;; def=PulseCore.Semantics.fst(79,9-79,15); use=PulseCore.Semantics.fst(79,5-79,7)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.Semantics.__proj__Mkstate__item__s @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe @u1 @x2)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe))
  :named PulseCore.Semantics_interpretation_Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe))
; interpretation_Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-57,23); use=PulseCore.Semantics.fst(55,5-57,23)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304 @u1))
     (and
      ;; def=PulseCore.Semantics.fst(55,5-57,23); use=PulseCore.Semantics.fst(55,5-57,23)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.Semantics.state @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304 @u1)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304))
  :named PulseCore.Semantics_interpretation_Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304))
; interpretation_Tm_arrow_21908728c1fd98e833474c735f756707
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(76,16-79,15); use=PulseCore.Semantics.fst(79,5-79,17)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_21908728c1fd98e833474c735f756707 @u1 @x2 @x3 @u4))
     (and
      ;; def=PulseCore.Semantics.fst(76,16-79,15); use=PulseCore.Semantics.fst(79,5-79,17)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 (PulseCore.Semantics.__proj__Mkstate__item__s @u1 @x2))
          (HasType @x6 @x3)
          (HasType @x7 (PulseCore.Semantics.__proj__Mkstate__item__s @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_21908728c1fd98e833474c735f756707.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Semantics.fst(76,16-79,15); use=PulseCore.Semantics.fst(79,5-79,17)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (PulseCore.Semantics.__proj__Mkstate__item__s @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_21908728c1fd98e833474c735f756707.2))
      ;; def=PulseCore.Semantics.fst(76,16-79,15); use=PulseCore.Semantics.fst(79,5-79,17)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 (PulseCore.Semantics.__proj__Mkstate__item__s @u1 @x2)) (HasType @x6 @x3))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_21908728c1fd98e833474c735f756707.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_21908728c1fd98e833474c735f756707 @u1 @x2 @x3 @u4)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_21908728c1fd98e833474c735f756707))
  :named PulseCore.Semantics_interpretation_Tm_arrow_21908728c1fd98e833474c735f756707))
; interpretation_Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(76,16-78,33); use=PulseCore.Semantics.fst(78,21-78,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 @x1 @u2 @x3 @u4))
     (and
      ;; def=PulseCore.Semantics.fst(76,16-78,33); use=PulseCore.Semantics.fst(78,21-78,33)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (PulseCore.Semantics.__proj__Mkstate__item__pred @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 @x1 @u2 @x3 @u4)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379))
  :named PulseCore.Semantics_interpretation_Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379))
; interpretation_Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__invariant; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 @u1 @x2))
     (and
      ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.Semantics.__proj__Mkstate__item__s @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 @u1 @x2)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62))
  :named PulseCore.Semantics_interpretation_Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62))
; interpretation_Tm_arrow_5c714bbec93ad99947468818d591a732
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-61,27); use=PulseCore.Semantics.fst(61,10-61,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5c714bbec93ad99947468818d591a732 @x1 @x2 @u3))
     (and
      ;; def=PulseCore.Semantics.fst(56,2-61,27); use=PulseCore.Semantics.fst(61,10-61,27)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_5c714bbec93ad99947468818d591a732.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Semantics.fst(56,2-61,27); use=PulseCore.Semantics.fst(61,10-61,27)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_5c714bbec93ad99947468818d591a732.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5c714bbec93ad99947468818d591a732 @x1 @x2 @u3)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_5c714bbec93ad99947468818d591a732))
  :named PulseCore.Semantics_interpretation_Tm_arrow_5c714bbec93ad99947468818d591a732))
; interpretation_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 @u1))
     (and
      ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.Semantics.state @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f07461e28a890c2e4de09153f332cd5b @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 @u1)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927))
  :named PulseCore.Semantics_interpretation_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927))
; interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-58,6); use=PulseCore.Semantics.fst(62,13-62,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3))
     (and
      ;; def=PulseCore.Semantics.fst(56,2-58,6); use=PulseCore.Semantics.fst(62,13-62,22)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named PulseCore.Semantics_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; interpretation_Tm_arrow_9867f554613998bda643e2841f361941
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(105,10-107,49); use=PulseCore.Semantics.fst(105,10-107,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9867f554613998bda643e2841f361941 @u1 @x2 @u3 @x4 @x5 @x6))
     (and
      ;; def=PulseCore.Semantics.fst(105,10-107,49); use=PulseCore.Semantics.fst(105,10-107,49)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x2))
         (HasType
          (ApplyTT @x0 @x7)
          (PulseCore.Semantics.st_sep
           @u1
           @u3
           @x2
           @x4
           (ApplyTT
            (ApplyTT (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u1) @x2) @x5)
            @x7)
           (Tm_abs_439291eb40d9ce9b18b4447b3a42943d @x4 @u1 @x2 @u3 @x6 @x7))))
        :pattern ((ApplyTT @x0 @x7))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_9867f554613998bda643e2841f361941.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9867f554613998bda643e2841f361941 @u1 @x2 @u3 @x4 @x5 @x6)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_9867f554613998bda643e2841f361941))
  :named PulseCore.Semantics_interpretation_Tm_arrow_9867f554613998bda643e2841f361941))
; interpretation_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(127,12-132,23); use=PulseCore.Semantics.fst(127,12-132,23)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845 @u1 @u2 @u3))
     (and
      ;; def=PulseCore.Semantics.fst(127,12-132,23); use=PulseCore.Semantics.fst(127,12-132,23)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.Semantics.state @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (PulseCore.Semantics.post @u1 @u2 @x4 @x5))
          (HasType @x7 @x5))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)
          (PulseCore.Semantics.m @u1 @u2 @u3 @x4 @x5 (ApplyTT @x6 @x7) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Semantics.fst(127,12-132,23); use=PulseCore.Semantics.fst(127,12-132,23)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (PulseCore.Semantics.state @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845.2))
      ;; def=PulseCore.Semantics.fst(127,12-132,23); use=PulseCore.Semantics.fst(127,12-132,23)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (PulseCore.Semantics.state @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845.3))
      ;; def=PulseCore.Semantics.fst(127,12-132,23); use=PulseCore.Semantics.fst(127,12-132,23)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.Semantics.state @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (PulseCore.Semantics.post @u1 @u2 @x4 @x5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845 @u1 @u2 @u3)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845))
  :named PulseCore.Semantics_interpretation_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845))
; interpretation_Tm_arrow_c48d805f0915885b4c0ef6025e6951f4
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__invariant; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c48d805f0915885b4c0ef6025e6951f4 @u1))
     (and
      ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.Semantics.state @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_c48d805f0915885b4c0ef6025e6951f4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c48d805f0915885b4c0ef6025e6951f4 @u1)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_c48d805f0915885b4c0ef6025e6951f4))
  :named PulseCore.Semantics_interpretation_Tm_arrow_c48d805f0915885b4c0ef6025e6951f4))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,17-33,18); use=PulseCore.Semantics.fst(33,23-33,34)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=PulseCore.Semantics.fst(33,17-33,18); use=PulseCore.Semantics.fst(33,23-33,34)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Semantics.fst(33,17-33,18); use=PulseCore.Semantics.fst(33,23-33,34)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named PulseCore.Semantics_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; interpretation_Tm_arrow_e78bfade9df6e59c144e6e6bc407b653
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__interp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-61,27); use=PulseCore.Semantics.fst(55,5-61,27)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e78bfade9df6e59c144e6e6bc407b653 @u1))
     (and
      ;; def=PulseCore.Semantics.fst(55,5-61,27); use=PulseCore.Semantics.fst(55,5-61,27)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.Semantics.state @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_e78bfade9df6e59c144e6e6bc407b653.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e78bfade9df6e59c144e6e6bc407b653 @u1)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_e78bfade9df6e59c144e6e6bc407b653))
  :named PulseCore.Semantics_interpretation_Tm_arrow_e78bfade9df6e59c144e6e6bc407b653))
; interpretation_Tm_arrow_f07461e28a890c2e4de09153f332cd5b
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f07461e28a890c2e4de09153f332cd5b @u1 @x2))
     (and
      ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x2))
          (HasType @x4 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_f07461e28a890c2e4de09153f332cd5b.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_f07461e28a890c2e4de09153f332cd5b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f07461e28a890c2e4de09153f332cd5b @u1 @x2)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_f07461e28a890c2e4de09153f332cd5b))
  :named PulseCore.Semantics_interpretation_Tm_arrow_f07461e28a890c2e4de09153f332cd5b))
; interpretation_Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__interp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-61,27); use=PulseCore.Semantics.fst(55,5-61,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a @u1 @x2))
     (and
      ;; def=PulseCore.Semantics.fst(55,5-61,27); use=PulseCore.Semantics.fst(55,5-61,27)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x2))
          (HasType @x4 (PulseCore.Semantics.__proj__Mkstate__item__s @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Semantics.fst(55,5-61,27); use=PulseCore.Semantics.fst(55,5-61,27)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a @u1 @x2)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a))
  :named PulseCore.Semantics_interpretation_Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a))
; interpretation_Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-57,23); use=PulseCore.Semantics.fst(57,10-57,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd @x1 @u2))
     ;; def=PulseCore.Semantics.fst(56,2-57,23); use=PulseCore.Semantics.fst(57,10-57,23)
     (forall ((@x3 Term))
      (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.int))
       :pattern ((ApplyTT @x0 @x3))
       :qid PulseCore.Semantics_interpretation_Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd @x1 @u2)))
    :qid PulseCore.Semantics_interpretation_Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd))
  :named PulseCore.Semantics_interpretation_Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd))
; interpretation_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-57,23); use=PulseCore.Semantics.fst(55,5-57,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 @u1 @x2))
     ;; def=PulseCore.Semantics.fst(55,5-57,23); use=PulseCore.Semantics.fst(55,5-57,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (PulseCore.Semantics.__proj__Mkstate__item__s @u1 @x2))
        (HasType (ApplyTT @x0 @x3) Prims.int))
       :pattern ((ApplyTT @x0 @x3))
       :qid PulseCore.Semantics_interpretation_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 @u1 @x2)))
    :qid PulseCore.Semantics_interpretation_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449))
  :named PulseCore.Semantics_interpretation_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449))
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
; Constructor base
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (is-PulseCore.Semantics.Act (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (=
      (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (PulseCore.Semantics.Act@base @u0 @u1 @u2 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_base_PulseCore.Semantics.Act))
  :named constructor_base_PulseCore.Semantics.Act))
; Constructor base
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (is-PulseCore.Semantics.Mkaction (PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     (=
      (PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      (PulseCore.Semantics.Mkaction@base @u0 @u1 @x4 @x5 @x6)))
    :pattern ((PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_base_PulseCore.Semantics.Mkaction))
  :named constructor_base_PulseCore.Semantics.Mkaction))
; Constructor base
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (implies
     (is-PulseCore.Semantics.Par (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (=
      (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Semantics.Par@base @u0 @u1 @u2 @x4 @x5 @x6 @x7 @x8 @x9)))
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid constructor_base_PulseCore.Semantics.Par))
  :named constructor_base_PulseCore.Semantics.Par))
; Constructor base
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (is-PulseCore.Semantics.Ret (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
     (=
      (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)
      (PulseCore.Semantics.Ret@base @u0 @u1 @u2 @x4 @x5 @x6)))
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid constructor_base_PulseCore.Semantics.Ret))
  :named constructor_base_PulseCore.Semantics.Ret))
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
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
   (! (= 299 (Term_constr_id (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_PulseCore.Semantics.Act))
  :named constructor_distinct_PulseCore.Semantics.Act))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 252 (Term_constr_id (PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_PulseCore.Semantics.Mkaction))
  :named constructor_distinct_PulseCore.Semantics.Mkaction))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= 152 (Term_constr_id (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_PulseCore.Semantics.Mkstate))
  :named constructor_distinct_PulseCore.Semantics.Mkstate))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (= 311 (Term_constr_id (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid constructor_distinct_PulseCore.Semantics.Par))
  :named constructor_distinct_PulseCore.Semantics.Par))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 287 (Term_constr_id (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)))
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_PulseCore.Semantics.Ret))
  :named constructor_distinct_PulseCore.Semantics.Ret))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 241 (Term_constr_id (PulseCore.Semantics.action @u0 @u1 @x2 @x3)))
    :pattern ((PulseCore.Semantics.action @u0 @u1 @x2 @x3))
    :qid constructor_distinct_PulseCore.Semantics.action))
  :named constructor_distinct_PulseCore.Semantics.action))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(127,5-127,6); use=PulseCore.Semantics.fst(127,5-127,6)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 280 (Term_constr_id (PulseCore.Semantics.m @u0 @u1 @u2 @x3 @x4 @x5 @x6)))
    :pattern ((PulseCore.Semantics.m @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_PulseCore.Semantics.m))
  :named constructor_distinct_PulseCore.Semantics.m))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe))
   (! (= 137 (Term_constr_id (PulseCore.Semantics.state @u0)))
    :pattern ((PulseCore.Semantics.state @u0))
    :qid constructor_distinct_PulseCore.Semantics.state))
  :named constructor_distinct_PulseCore.Semantics.state))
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
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x10 @x11 @x12 @x13))
     (and
      (= @x6 @x13)
      (= (PulseCore.Semantics.__proj__Mkaction__item__pre @u1 @u3 @x10 @x7 @x8) @x12)
      (= @x5 @x11)
      (HasTypeFuel @u0 @x10 (PulseCore.Semantics.state @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (PulseCore.Semantics.post @u1 @u2 @x10 @x5))
      (HasTypeFuel @u0 @x7 (Tm_type @u3))
      (HasTypeFuel @u0 @x8 (PulseCore.Semantics.action @u1 @u3 @x10 @x7))
      (HasTypeFuel
       @u0
       @x9
       (Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a @x7 @x10 @x5 @x8 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x10 @x11 @x12 @x13)))
    :qid data_elim_PulseCore.Semantics.Act))
  :named data_elim_PulseCore.Semantics.Act))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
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
      (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (PulseCore.Semantics.action @u1 @u2 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x8 (PulseCore.Semantics.state @u1))
      (HasTypeFuel @u0 @x9 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x8))
      (HasTypeFuel @u0 @x6 (PulseCore.Semantics.post @u1 @u2 @x8 @x9))
      (HasTypeFuel @u0 @x7 (Tm_arrow_9867f554613998bda643e2841f361941 @u1 @x8 @u2 @x9 @x5 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (PulseCore.Semantics.action @u1 @u2 @x8 @x9)))
    :qid data_elim_PulseCore.Semantics.Mkaction))
  :named data_elim_PulseCore.Semantics.Mkaction))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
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
      (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Semantics.state @u1))
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd @x2 @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x5 @x4)
      (HasTypeFuel @u0 @x6 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x4 @u1))
      (HasTypeFuel @u0 @x7 (Tm_arrow_5c714bbec93ad99947468818d591a732 @x4 @x2 @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x2 @x4 @u1))
      (HasTypeFuel @u0 @x9 (Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 @u1 @x4 @x6 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (PulseCore.Semantics.state @u1)))
    :qid data_elim_PulseCore.Semantics.Mkstate))
  :named data_elim_PulseCore.Semantics.Mkstate))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x11 @x12 @x13 @x14))
     (and
      (= @x9 @x14)
      (=
       (ApplyTT
        (ApplyTT (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u1) @x11) @x5)
        @x8)
       @x13)
      (= @x7 @x12)
      (HasTypeFuel @u0 @x11 (PulseCore.Semantics.state @u1))
      (HasTypeFuel @u0 @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x11))
      (HasTypeFuel
       @u0
       @x6
       (PulseCore.Semantics.m
        @u1
        @u2
        @u3
        @x11
        (Pulse.Lib.Raise.raise_t U_zero @u2 (Pulse.Lib.Raise.raisable_inst U_zero @u2) Prims.unit)
        @x5
        (PulseCore.Semantics.as_post
         @u1
         @u2
         @x11
         (Pulse.Lib.Raise.raise_t U_zero @u2 (Pulse.Lib.Raise.raisable_inst U_zero @u2) Prims.unit)
         (PulseCore.Semantics.__proj__Mkstate__item__emp @u1 @x11))))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x8 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x11))
      (HasTypeFuel @u0 @x9 (PulseCore.Semantics.post @u1 @u2 @x11 @x7))
      (HasTypeFuel @u0 @x10 (PulseCore.Semantics.m @u1 @u2 @u3 @x11 @x7 @x8 @x9))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x11 @x12 @x13 @x14)))
    :qid data_elim_PulseCore.Semantics.Par))
  :named data_elim_PulseCore.Semantics.Par))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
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
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x8 @x9 @x10 @x11))
     (and
      (= @x6 @x11)
      (= (ApplyTT @x6 @x7) @x10)
      (= @x5 @x9)
      (HasTypeFuel @u0 @x8 (PulseCore.Semantics.state @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (PulseCore.Semantics.post @u1 @u2 @x8 @x5))
      (HasTypeFuel @u0 @x7 @x5)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x8 @x9 @x10 @x11)))
    :qid data_elim_PulseCore.Semantics.Ret))
  :named data_elim_PulseCore.Semantics.Ret))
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
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (and
      (HasTypeFuel @u0 @x4 (PulseCore.Semantics.state @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (PulseCore.Semantics.post @u1 @u2 @x4 @x5))
      (HasTypeFuel @u0 @x7 (Tm_type @u3))
      (HasTypeFuel @u0 @x8 (PulseCore.Semantics.action @u1 @u3 @x4 @x7))
      (HasTypeFuel @u0 @x9 (Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a @x7 @x4 @x5 @x8 @x6))
      (= @x5 @x10)
      (= (PulseCore.Semantics.__proj__Mkaction__item__pre @u1 @u3 @x4 @x7 @x8) @x11)
      (= @x6 @x12))
     (HasTypeFuel
      @u0
      (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x4 @x10 @x11 @x12)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x4 @x10 @x11 @x12)))
    :qid data_typing_intro_PulseCore.Semantics.Act@tok))
  :named data_typing_intro_PulseCore.Semantics.Act@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (PulseCore.Semantics.state @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x3))
      (HasTypeFuel @u0 @x6 (PulseCore.Semantics.post @u1 @u2 @x3 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_9867f554613998bda643e2841f361941 @u1 @x3 @u2 @x4 @x5 @x6)))
     (HasTypeFuel
      @u0
      (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (PulseCore.Semantics.action @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (PulseCore.Semantics.action @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_PulseCore.Semantics.Mkaction@tok))
  :named data_typing_intro_PulseCore.Semantics.Mkaction@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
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
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd @x2 @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x5 @x4)
      (HasTypeFuel @u0 @x6 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x4 @u1))
      (HasTypeFuel @u0 @x7 (Tm_arrow_5c714bbec93ad99947468818d591a732 @x4 @x2 @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x2 @x4 @u1))
      (HasTypeFuel @u0 @x9 (Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 @u1 @x4 @x6 @x5)))
     (HasTypeFuel
      @u0
      (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Semantics.state @u1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (PulseCore.Semantics.state @u1)))
    :qid data_typing_intro_PulseCore.Semantics.Mkstate@tok))
  :named data_typing_intro_PulseCore.Semantics.Mkstate@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x4 (PulseCore.Semantics.state @u1))
      (HasTypeFuel @u0 @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x4))
      (HasTypeFuel
       @u0
       @x6
       (PulseCore.Semantics.m
        @u1
        @u2
        @u3
        @x4
        (Pulse.Lib.Raise.raise_t U_zero @u2 (Pulse.Lib.Raise.raisable_inst U_zero @u2) Prims.unit)
        @x5
        (PulseCore.Semantics.as_post
         @u1
         @u2
         @x4
         (Pulse.Lib.Raise.raise_t U_zero @u2 (Pulse.Lib.Raise.raisable_inst U_zero @u2) Prims.unit)
         (PulseCore.Semantics.__proj__Mkstate__item__emp @u1 @x4))))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x8 (PulseCore.Semantics.__proj__Mkstate__item__pred @u1 @x4))
      (HasTypeFuel @u0 @x9 (PulseCore.Semantics.post @u1 @u2 @x4 @x7))
      (HasTypeFuel @u0 @x10 (PulseCore.Semantics.m @u1 @u2 @u3 @x4 @x7 @x8 @x9))
      (= @x7 @x11)
      (=
       (ApplyTT
        (ApplyTT (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u1) @x4) @x5)
        @x8)
       @x12)
      (= @x9 @x13))
     (HasTypeFuel
      @u0
      (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x4 @x11 @x12 @x13)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x4 @x11 @x12 @x13)))
    :qid data_typing_intro_PulseCore.Semantics.Par@tok))
  :named data_typing_intro_PulseCore.Semantics.Par@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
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
     (@x10 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x4 (PulseCore.Semantics.state @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (PulseCore.Semantics.post @u1 @u2 @x4 @x5))
      (HasTypeFuel @u0 @x7 @x5)
      (= @x5 @x8)
      (= (ApplyTT @x6 @x7) @x9)
      (= @x6 @x10))
     (HasTypeFuel
      @u0
      (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x4 @x8 @x9 @x10)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x4 @x8 @x9 @x10)))
    :qid data_typing_intro_PulseCore.Semantics.Ret@tok))
  :named data_typing_intro_PulseCore.Semantics.Ret@tok))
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
; Equation for PulseCore.IndirectionTheorySep.affine_prop
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(96,4-96,15); use=PulseCore.IndirectionTheorySep.fsti(96,4-96,15)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.affine_prop @x0)
     (Prims.l_Forall
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.IndirectionTheorySep.mem
      (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.affine_prop @x0))
    :qid defn_equation_PulseCore.IndirectionTheorySep.affine_prop))
  :named defn_equation_PulseCore.IndirectionTheorySep.affine_prop))
; Equation for PulseCore.Semantics.associative
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,4-33,15); use=PulseCore.Semantics.fst(33,4-33,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Semantics.associative @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u0 @x2)))
    :pattern ((PulseCore.Semantics.associative @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Semantics.associative))
  :named defn_equation_PulseCore.Semantics.associative))
; Equation for PulseCore.Semantics.commutative
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(36,4-36,15); use=PulseCore.Semantics.fst(36,4-36,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Semantics.commutative @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2)))
    :pattern ((PulseCore.Semantics.commutative @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Semantics.commutative))
  :named defn_equation_PulseCore.Semantics.commutative))
; Equation for PulseCore.Semantics.is_unit
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(39,4-39,11); use=PulseCore.Semantics.fst(39,4-39,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u0 @x3 @x2)))
    :pattern ((PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3))
    :qid defn_equation_PulseCore.Semantics.is_unit))
  :named defn_equation_PulseCore.Semantics.is_unit))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; equality for proxy
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.Semantics.Ret@tok @u0 @u1 @u2) @x3) @x4) @x5)
      @x6)
     (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (PulseCore.Semantics.Ret@tok @u0 @u1 @u2) @x3) @x4) @x5)
       @x6))
    :qid equality_tok_PulseCore.Semantics.Ret@tok))
  :named equality_tok_PulseCore.Semantics.Ret@tok))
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
; Equation for Pulse.Lib.Core.emp
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(40,4-40,7); use=Pulse.Lib.Core.fst(40,4-40,7)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Core.fst(40,4-40,7); use=Pulse.Lib.Core.fst(40,4-40,7)
     (Pulse.Lib.Core.emp @u0)
     (PulseCore.InstantiatedSemantics.emp Dummy_value))
    :pattern
     (;; def=Pulse.Lib.Core.fst(40,4-40,7); use=Pulse.Lib.Core.fst(40,4-40,7)
      (Pulse.Lib.Core.emp @u0))
    :qid equation_Pulse.Lib.Core.emp))
  :named equation_Pulse.Lib.Core.emp))
; Equation for Pulse.Lib.Core.loc
;;; Fact-ids: Name Pulse.Lib.Core.loc; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(193,4-193,7); use=Pulse.Lib.Core.fst(193,4-193,7)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.loc @x0) (PulseCore.IndirectionTheorySep.loc @x0))
    :pattern ((Pulse.Lib.Core.loc @x0))
    :qid equation_Pulse.Lib.Core.loc))
  :named equation_Pulse.Lib.Core.loc))
; Equation for Pulse.Lib.Core.on
;;; Fact-ids: Name Pulse.Lib.Core.on; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(198,4-198,6); use=Pulse.Lib.Core.fst(198,4-198,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Core.on @x0 @x1) (PulseCore.IndirectionTheorySep.on @x0 @x1))
    :pattern ((Pulse.Lib.Core.on @x0 @x1))
    :qid equation_Pulse.Lib.Core.on))
  :named equation_Pulse.Lib.Core.on))
; Equation for Pulse.Lib.Core.op_Star_Star
;;; Fact-ids: Name Pulse.Lib.Core.op_Star_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(44,4-44,16); use=Pulse.Lib.Core.fst(44,4-44,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.op_Star_Star @x0 @x1)
     (PulseCore.InstantiatedSemantics.op_Star_Star @x0 @x1))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid equation_Pulse.Lib.Core.op_Star_Star))
  :named equation_Pulse.Lib.Core.op_Star_Star))
; Equation for Pulse.Lib.Core.slprop
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.slprop PulseCore.InstantiatedSemantics.slprop)
  :named equation_Pulse.Lib.Core.slprop))
; Equation for Pulse.Lib.Core.stt_div
;;; Fact-ids: Name Pulse.Lib.Core.stt_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(148,4-148,11); use=Pulse.Lib.Core.fst(148,4-148,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Core.stt_div @u0 @x1 @x2 @x3)
     (PulseCore.InstantiatedSemantics.stt @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.stt_div @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.stt_div))
  :named equation_Pulse.Lib.Core.stt_div))
; Equation for Pulse.Lib.Core.timeless
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(38,4-38,12); use=Pulse.Lib.Core.fst(38,4-38,12)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.timeless @x0) (PulseCore.IndirectionTheorySep.timeless @x0))
    :pattern ((Pulse.Lib.Core.timeless @x0))
    :qid equation_Pulse.Lib.Core.timeless))
  :named equation_Pulse.Lib.Core.timeless))
; Equation for Pulse.Lib.Core.timeless_emp
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.timeless_emp Tm_unit) :named equation_Pulse.Lib.Core.timeless_emp))
; Equation for Pulse.Lib.Core.timeless_slprop
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.timeless_slprop Tm_refine_871d4c483a400b90d0aaa19c61422280)
  :named equation_Pulse.Lib.Core.timeless_slprop))
; Equation for PulseCore.BaseHeapSig.disjoint_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.disjoint_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,4-13,16); use=PulseCore.BaseHeapSig.fsti(13,4-13,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2) (PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.disjoint_mem))
  :named equation_PulseCore.BaseHeapSig.disjoint_mem))
; Equation for PulseCore.BaseHeapSig.join_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,4-15,12); use=PulseCore.BaseHeapSig.fsti(15,4-15,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2) (PulseCore.Heap2.join @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.join_mem))
  :named equation_PulseCore.BaseHeapSig.join_mem))
; Equation for PulseCore.BaseHeapSig.mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.mem @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid equation_PulseCore.BaseHeapSig.mem))
  :named equation_PulseCore.BaseHeapSig.mem))
; Equation for PulseCore.HoareStateMonad.ens_t
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,4-20,9); use=PulseCore.HoareStateMonad.fsti(20,4-20,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3)
     (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x2 @x3 @u0 @u1))
    :pattern ((PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid equation_PulseCore.HoareStateMonad.ens_t))
  :named equation_PulseCore.HoareStateMonad.ens_t))
; Equation for PulseCore.HoareStateMonad.req_t
;;; Fact-ids: Name PulseCore.HoareStateMonad.req_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(19,4-19,9); use=PulseCore.HoareStateMonad.fsti(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.HoareStateMonad.req_t @u0 @x1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((PulseCore.HoareStateMonad.req_t @u0 @x1))
    :qid equation_PulseCore.HoareStateMonad.req_t))
  :named equation_PulseCore.HoareStateMonad.req_t))
; Equation for PulseCore.HoareStateMonad.st
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(22,4-22,6); use=PulseCore.HoareStateMonad.fsti(22,4-22,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x4 @x2 @u1 @x5 @x3))
    :pattern ((PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.HoareStateMonad.st))
  :named equation_PulseCore.HoareStateMonad.st))
; Equation for PulseCore.IndirectionTheorySep.affine_prop
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(96,4-96,15); use=PulseCore.IndirectionTheorySep.fsti(96,4-96,15)
  (forall ((@x0 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.affine_prop @x0))
     ;; def=PulseCore.IndirectionTheorySep.fsti(97,2-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,2-97,63)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 PulseCore.IndirectionTheorySep.mem)
         (HasType @x2 PulseCore.IndirectionTheorySep.mem)
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,22-97,26); use=PulseCore.IndirectionTheorySep.fsti(97,22-97,26)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fsti(97,22-97,26); use=PulseCore.IndirectionTheorySep.fsti(97,22-97,26)
          (ApplyTT @x0 @x1))
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,30-97,44); use=PulseCore.IndirectionTheorySep.fsti(97,30-97,44)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fsti(97,30-97,44); use=PulseCore.IndirectionTheorySep.fsti(97,30-97,44)
          (PulseCore.IndirectionTheorySep.disjoint @x1 @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(97,49-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,49-97,63)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,49-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,49-97,63)
         (ApplyTT @x0 (PulseCore.IndirectionTheorySep.join @x1 @x2))))
       :qid equation_PulseCore.IndirectionTheorySep.affine_prop.1)))
    :pattern ((PulseCore.IndirectionTheorySep.affine_prop @x0))
    :qid equation_PulseCore.IndirectionTheorySep.affine_prop))
  :named equation_PulseCore.IndirectionTheorySep.affine_prop))
; Equation for PulseCore.IndirectionTheorySep.budget
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.budget; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(31,4-31,10); use=PulseCore.IndirectionTheorySep.fsti(31,4-31,10)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.budget @x0)
     (Prims.op_Subtraction
      (Prims.op_Subtraction
       (PulseCore.IndirectionTheorySep.level @x0)
       (PulseCore.IndirectionTheorySep.credits @x0))
      (BoxInt 1)))
    :pattern ((PulseCore.IndirectionTheorySep.budget @x0))
    :qid equation_PulseCore.IndirectionTheorySep.budget))
  :named equation_PulseCore.IndirectionTheorySep.budget))
; Equation for PulseCore.IndirectionTheorySep.full_mem
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.full_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (= PulseCore.IndirectionTheorySep.full_mem Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e)
  :named equation_PulseCore.IndirectionTheorySep.full_mem))
; Equation for PulseCore.IndirectionTheorySep.inames
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inames; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (=
   PulseCore.IndirectionTheorySep.inames
   (FStar.GhostSet.set U_zero PulseCore.IndirectionTheorySep.iref))
  :named equation_PulseCore.IndirectionTheorySep.inames))
; Equation for PulseCore.IndirectionTheorySep.is_full
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.is_full; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(53,4-53,11); use=PulseCore.IndirectionTheorySep.fsti(53,4-53,11)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.is_full @x0)
     (PulseCore.MemoryAlt.full_mem_pred U_zero (PulseCore.IndirectionTheorySep.timeless_mem_of @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.is_full @x0))
    :qid equation_PulseCore.IndirectionTheorySep.is_full))
  :named equation_PulseCore.IndirectionTheorySep.is_full))
; Equation for PulseCore.IndirectionTheorySep.mem_invariant
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_invariant; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(291,4-291,17); use=PulseCore.IndirectionTheorySep.fsti(291,4-291,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.mem_invariant @x0 @x1)
     (PulseCore.IndirectionTheorySep.hogs_invariant @x0 @x1))
    :pattern ((PulseCore.IndirectionTheorySep.mem_invariant @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.mem_invariant))
  :named equation_PulseCore.IndirectionTheorySep.mem_invariant))
; Equation for PulseCore.IndirectionTheorySep.timeless
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(203,4-203,12); use=PulseCore.IndirectionTheorySep.fsti(203,4-203,12)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.timeless @x0)
     (PulseCore.IndirectionTheorySep.implies (PulseCore.IndirectionTheorySep.later @x0) @x0))
    :pattern ((PulseCore.IndirectionTheorySep.timeless @x0))
    :qid equation_PulseCore.IndirectionTheorySep.timeless))
  :named equation_PulseCore.IndirectionTheorySep.timeless))
; Equation for PulseCore.IndirectionTheorySep.timeless_mem
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (= PulseCore.IndirectionTheorySep.timeless_mem (PulseCore.MemoryAlt.mem U_zero))
  :named equation_PulseCore.IndirectionTheorySep.timeless_mem))
; Equation for PulseCore.InstantiatedSemantics._eq
;;; Fact-ids: Name PulseCore.InstantiatedSemantics._eq; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (= PulseCore.InstantiatedSemantics._eq Tm_unit)
  :named equation_PulseCore.InstantiatedSemantics._eq))
; Equation for PulseCore.InstantiatedSemantics.emp
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.emp; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(47,4-47,7); use=PulseCore.InstantiatedSemantics.fst(47,4-47,7)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.InstantiatedSemantics.fst(47,4-47,7); use=PulseCore.InstantiatedSemantics.fst(47,4-47,7)
     (PulseCore.InstantiatedSemantics.emp @u0)
     (PulseCore.IndirectionTheorySep.emp Dummy_value))
    :pattern
     (;; def=PulseCore.InstantiatedSemantics.fst(47,4-47,7); use=PulseCore.InstantiatedSemantics.fst(47,4-47,7)
      (PulseCore.InstantiatedSemantics.emp @u0))
    :qid equation_PulseCore.InstantiatedSemantics.emp))
  :named equation_PulseCore.InstantiatedSemantics.emp))
; Equation for PulseCore.InstantiatedSemantics.laws
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.laws; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(24,4-24,8); use=PulseCore.InstantiatedSemantics.fst(24,4-24,8)
  (forall ((@x0 Term))
   (! (= (PulseCore.InstantiatedSemantics.laws @x0) Tm_unit)
    :pattern ((PulseCore.InstantiatedSemantics.laws @x0))
    :qid equation_PulseCore.InstantiatedSemantics.laws))
  :named equation_PulseCore.InstantiatedSemantics.laws))
; Equation for PulseCore.InstantiatedSemantics.lower
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.lower; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(84,4-84,9); use=PulseCore.InstantiatedSemantics.fst(84,4-84,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.lower @u0 @x1)
     (Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a @x1))
    :pattern ((PulseCore.InstantiatedSemantics.lower @u0 @x1))
    :qid equation_PulseCore.InstantiatedSemantics.lower))
  :named equation_PulseCore.InstantiatedSemantics.lower))
; Equation for PulseCore.InstantiatedSemantics.op_Star_Star
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.op_Star_Star; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(50,4-50,16); use=PulseCore.InstantiatedSemantics.fst(50,4-50,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.op_Star_Star @x0 @x1)
     (PulseCore.IndirectionTheorySep.star @x0 @x1))
    :pattern ((PulseCore.InstantiatedSemantics.op_Star_Star @x0 @x1))
    :qid equation_PulseCore.InstantiatedSemantics.op_Star_Star))
  :named equation_PulseCore.InstantiatedSemantics.op_Star_Star))
; Equation for PulseCore.InstantiatedSemantics.slprop
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (= PulseCore.InstantiatedSemantics.slprop PulseCore.IndirectionTheorySep.slprop)
  :named equation_PulseCore.InstantiatedSemantics.slprop))
; Equation for PulseCore.InstantiatedSemantics.state
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.state; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(43,4-43,9); use=PulseCore.InstantiatedSemantics.fst(43,4-43,9)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.InstantiatedSemantics.fst(43,4-43,9); use=PulseCore.InstantiatedSemantics.fst(43,4-43,9)
     (PulseCore.InstantiatedSemantics.state @u0)
     (PulseCore.InstantiatedSemantics.state0
      (FStar.GhostSet.empty U_zero PulseCore.IndirectionTheorySep.iref)))
    :pattern
     (;; def=PulseCore.InstantiatedSemantics.fst(43,4-43,9); use=PulseCore.InstantiatedSemantics.fst(43,4-43,9)
      (PulseCore.InstantiatedSemantics.state @u0))
    :qid equation_PulseCore.InstantiatedSemantics.state))
  :named equation_PulseCore.InstantiatedSemantics.state))
; Equation for PulseCore.InstantiatedSemantics.state0
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.state0; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(32,4-32,10); use=PulseCore.InstantiatedSemantics.fst(32,4-32,10)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.state0 @x0)
     (PulseCore.Semantics.Mkstate
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.IndirectionTheorySep.full_mem
      PulseCore.IndirectionTheorySep.budget@tok
      PulseCore.IndirectionTheorySep.slprop
      (PulseCore.IndirectionTheorySep.emp Dummy_value)
      PulseCore.IndirectionTheorySep.star@tok
      PulseCore.IndirectionTheorySep.interp@tok
      (ApplyTT PulseCore.IndirectionTheorySep.mem_invariant@tok @x0)
      (PulseCore.InstantiatedSemantics.laws Tm_unit)))
    :pattern ((PulseCore.InstantiatedSemantics.state0 @x0))
    :qid equation_PulseCore.InstantiatedSemantics.state0))
  :named equation_PulseCore.InstantiatedSemantics.state0))
; Equation for PulseCore.InstantiatedSemantics.stt
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.stt; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(85,4-85,7); use=PulseCore.InstantiatedSemantics.fst(85,4-85,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.stt @u0 @x1 @x2 @x3)
     (PulseCore.InstantiatedSemantics.lower
      (U_max
       (U_succ
        (U_succ
         (U_succ
          (U_succ
           (U_succ
            (U_succ
             (U_succ
              (U_succ
               (U_succ
                (U_succ
                 (U_succ
                  (U_succ
                   (U_succ
                    (U_succ
                     (U_succ
                      (U_succ
                       (U_succ
                        (U_succ
                         (U_succ
                          (U_succ
                           (U_succ
                            (U_succ
                             (U_succ
                              (U_succ
                               (U_succ
                                (U_succ
                                 (U_succ
                                  (U_succ
                                   (U_succ
                                    (U_succ
                                     (U_succ
                                      (U_succ
                                       (U_succ
                                        (U_succ
                                         (U_succ
                                          (U_succ
                                           (U_succ
                                            (U_succ
                                             (U_succ
                                              (U_succ
                                               (U_succ
                                                (U_succ
                                                 (U_succ
                                                  (U_succ
                                                   (U_succ
                                                    (U_succ
                                                     (U_succ
                                                      (U_succ
                                                       (U_succ
                                                        (U_succ
                                                         (U_succ
                                                          (U_succ
                                                           (U_succ
                                                            (U_succ
                                                             (U_succ
                                                              (U_succ
                                                               (U_succ
                                                                (U_succ
                                                                 (U_succ
                                                                  (U_succ
                                                                   (U_succ
                                                                    (U_succ
                                                                     (U_succ
                                                                      (U_succ
                                                                       (U_succ
                                                                        (U_succ
                                                                         (U_succ
                                                                          (U_succ
                                                                           (U_succ
                                                                            (U_succ
                                                                             (U_succ
                                                                              (U_succ
                                                                               (U_succ
                                                                                (U_succ
                                                                                 (U_succ
                                                                                  (U_succ
                                                                                   (U_succ
                                                                                    (U_succ
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        (U_succ
                                                                                         (U_succ
                                                                                          (U_succ
                                                                                           (U_succ
                                                                                            (U_succ
                                                                                             (U_succ
                                                                                              (U_succ
                                                                                               (U_succ
                                                                                                (U_succ
                                                                                                 (U_succ
                                                                                                  (U_succ
                                                                                                   (U_succ
                                                                                                    (U_succ
                                                                                                     (U_succ
                                                                                                      (U_succ
                                                                                                       (U_succ
                                                                                                        (U_succ
                                                                                                         (U_succ
                                                                                                          (U_succ
                                                                                                           (U_succ
                                                                                                            U_zero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
       (U_succ @u0))
      (PulseCore.Semantics.m
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       @u0
       (U_succ
        (U_succ
         (U_succ
          (U_succ
           (U_succ
            (U_succ
             (U_succ
              (U_succ
               (U_succ
                (U_succ
                 (U_succ
                  (U_succ
                   (U_succ
                    (U_succ
                     (U_succ
                      (U_succ
                       (U_succ
                        (U_succ
                         (U_succ
                          (U_succ
                           (U_succ
                            (U_succ
                             (U_succ
                              (U_succ
                               (U_succ
                                (U_succ
                                 (U_succ
                                  (U_succ
                                   (U_succ
                                    (U_succ
                                     (U_succ
                                      (U_succ
                                       (U_succ
                                        (U_succ
                                         (U_succ
                                          (U_succ
                                           (U_succ
                                            (U_succ
                                             (U_succ
                                              (U_succ
                                               (U_succ
                                                (U_succ
                                                 (U_succ
                                                  (U_succ
                                                   (U_succ
                                                    (U_succ
                                                     (U_succ
                                                      (U_succ
                                                       (U_succ
                                                        (U_succ
                                                         (U_succ
                                                          (U_succ
                                                           (U_succ
                                                            (U_succ
                                                             (U_succ
                                                              (U_succ
                                                               (U_succ
                                                                (U_succ
                                                                 (U_succ
                                                                  (U_succ
                                                                   (U_succ
                                                                    (U_succ
                                                                     (U_succ
                                                                      (U_succ
                                                                       (U_succ
                                                                        (U_succ
                                                                         (U_succ
                                                                          (U_succ
                                                                           (U_succ
                                                                            (U_succ
                                                                             (U_succ
                                                                              (U_succ
                                                                               (U_succ
                                                                                (U_succ
                                                                                 (U_succ
                                                                                  (U_succ
                                                                                   (U_succ
                                                                                    (U_succ
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        (U_succ
                                                                                         (U_succ
                                                                                          (U_succ
                                                                                           (U_succ
                                                                                            (U_succ
                                                                                             (U_succ
                                                                                              (U_succ
                                                                                               (U_succ
                                                                                                (U_succ
                                                                                                 (U_succ
                                                                                                  (U_succ
                                                                                                   (U_succ
                                                                                                    (U_succ
                                                                                                     (U_succ
                                                                                                      (U_succ
                                                                                                       (U_succ
                                                                                                        (U_succ
                                                                                                         (U_succ
                                                                                                          (U_succ
                                                                                                           U_zero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
       (PulseCore.InstantiatedSemantics.state Dummy_value)
       @x1
       @x2
       (FStar.FunctionalExtensionality.on_domain
        @u0
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        @x1
        (Tm_abs_5d661bc29de5f662578799836804c095 @x1 @u0)
        @x3))))
    :pattern ((PulseCore.InstantiatedSemantics.stt @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.InstantiatedSemantics.stt))
  :named equation_PulseCore.InstantiatedSemantics.stt))
; Equation for PulseCore.MemoryAlt.mem
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.mem @u0) (PulseCore.BaseHeapSig.mem (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid equation_PulseCore.MemoryAlt.mem))
  :named equation_PulseCore.MemoryAlt.mem))
; Equation for PulseCore.Semantics.as_post
;;; Fact-ids: Name PulseCore.Semantics.as_post; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(111,4-111,11); use=PulseCore.Semantics.fst(111,4-111,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Semantics.as_post @u0 @u1 @x2 @x3 @x4)
     (FStar.FunctionalExtensionality.on_domain
      @u1
      @u0
      @x3
      (Tm_abs_98d2b5c72d6e9d2a217f21298096b281 @x3 @u0 @u1 @x2)
      (Tm_abs_9d6e553e83c4aa6e53b943eb9151e741 @x3 @u0 @x2 @u1 @x4)))
    :pattern ((PulseCore.Semantics.as_post @u0 @u1 @x2 @x3 @x4))
    :qid equation_PulseCore.Semantics.as_post))
  :named equation_PulseCore.Semantics.as_post))
; Equation for PulseCore.Semantics.associative
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,4-33,15); use=PulseCore.Semantics.fst(33,4-33,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Semantics.associative @u0 @x1 @x2))
     ;; def=PulseCore.Semantics.fst(34,2-34,42); use=PulseCore.Semantics.fst(34,2-34,42)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=PulseCore.Semantics.fst(34,16-34,42); use=PulseCore.Semantics.fst(34,16-34,42)
        (=
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)))
       :qid equation_PulseCore.Semantics.associative.1)))
    :pattern ((PulseCore.Semantics.associative @u0 @x1 @x2))
    :qid equation_PulseCore.Semantics.associative))
  :named equation_PulseCore.Semantics.associative))
; Equation for PulseCore.Semantics.commutative
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(36,4-36,15); use=PulseCore.Semantics.fst(36,4-36,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Semantics.commutative @u0 @x1 @x2))
     ;; def=PulseCore.Semantics.fst(37,2-37,28); use=PulseCore.Semantics.fst(37,2-37,28)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=PulseCore.Semantics.fst(37,14-37,28); use=PulseCore.Semantics.fst(37,14-37,28)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid equation_PulseCore.Semantics.commutative.1)))
    :pattern ((PulseCore.Semantics.commutative @u0 @x1 @x2))
    :qid equation_PulseCore.Semantics.commutative))
  :named equation_PulseCore.Semantics.commutative))
; Equation for PulseCore.Semantics.is_unit
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(39,4-39,11); use=PulseCore.Semantics.fst(39,4-39,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3))
     ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=PulseCore.Semantics.fst(40,12-40,36); use=PulseCore.Semantics.fst(40,12-40,36)
        (and
         ;; def=PulseCore.Semantics.fst(40,12-40,22); use=PulseCore.Semantics.fst(40,12-40,22)
         (= (ApplyTT (ApplyTT @x3 @x2) @x4) @x4)
         ;; def=PulseCore.Semantics.fst(40,26-40,36); use=PulseCore.Semantics.fst(40,26-40,36)
         (= (ApplyTT (ApplyTT @x3 @x4) @x2) @x4)))
       :qid equation_PulseCore.Semantics.is_unit.1)))
    :pattern ((PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Semantics.is_unit))
  :named equation_PulseCore.Semantics.is_unit))
; Equation for PulseCore.Semantics.post
;;; Fact-ids: Name PulseCore.Semantics.post; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(67,4-67,8); use=PulseCore.Semantics.fst(67,4-67,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Semantics.post @u0 @u1 @x2 @x3)
     (FStar.FunctionalExtensionality.restricted_t
      @u1
      @u0
      @x3
      (Tm_abs_98d2b5c72d6e9d2a217f21298096b281 @x3 @u0 @u1 @x2)))
    :pattern ((PulseCore.Semantics.post @u0 @u1 @x2 @x3))
    :qid equation_PulseCore.Semantics.post))
  :named equation_PulseCore.Semantics.post))
; Equation for PulseCore.Semantics.st_sep
;;; Fact-ids: Name PulseCore.Semantics.st_sep; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(83,4-83,10); use=PulseCore.Semantics.fst(83,4-83,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Semantics.st_sep @u0 @u1 @x2 @x3 @x4 @x5)
     (PulseCore.Semantics.st_sep_aux
      @u0
      @u1
      @x2
      (PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x2)
      @x3
      @x4
      @x5))
    :pattern ((PulseCore.Semantics.st_sep @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.Semantics.st_sep))
  :named equation_PulseCore.Semantics.st_sep))
; Equation for PulseCore.Semantics.st_sep_aux
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(74,4-74,14); use=PulseCore.Semantics.fst(74,4-74,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Semantics.st_sep_aux @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (PulseCore.HoareStateMonad.st
      @u0
      @u1
      (PulseCore.Semantics.__proj__Mkstate__item__s @u0 @x2)
      @x4
      (Tm_abs_a203691f351850021469775afca4b410 @u0 @x2 @x5 @x3)
      (Tm_abs_e97c535ebdea66bb674cbae04d3b7e10 @u0 @x2 @x4 @u1 @x6 @x3)))
    :pattern ((PulseCore.Semantics.st_sep_aux @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_PulseCore.Semantics.st_sep_aux))
  :named equation_PulseCore.Semantics.st_sep_aux))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; fresh token
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 290 (Term_constr_id (PulseCore.Semantics.Ret@tok @u0 @u1 @u2)))
    :pattern ((PulseCore.Semantics.Ret@tok @u0 @u1 @u2))
    :qid fresh_token_PulseCore.Semantics.Ret@tok))
  :named fresh_token_PulseCore.Semantics.Ret@tok))
; fresh token
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 242 (Term_constr_id (PulseCore.Semantics.action@tok @u0 @u1)))
    :pattern ((PulseCore.Semantics.action@tok @u0 @u1))
    :qid fresh_token_PulseCore.Semantics.action@tok))
  :named fresh_token_PulseCore.Semantics.action@tok))
; fresh token
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 281 (Term_constr_id (PulseCore.Semantics.m@tok @u0 @u1 @u2)))
    :pattern ((PulseCore.Semantics.m@tok @u0 @u1 @u2))
    :qid fresh_token_PulseCore.Semantics.m@tok))
  :named fresh_token_PulseCore.Semantics.m@tok))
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
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (PulseCore.Semantics.action @u2 @u3 @x4 @x5))
     (and
      (is-PulseCore.Semantics.Mkaction @x1)
      (= @u2 (PulseCore.Semantics.Mkaction_@0 @x1))
      (= @u3 (PulseCore.Semantics.Mkaction_@1 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (PulseCore.Semantics.action @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_PulseCore.Semantics.action))
  :named fuel_guarded_inversion_PulseCore.Semantics.action))
; inversion axiom
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(127,5-127,6); use=PulseCore.Semantics.fst(127,5-127,6)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (PulseCore.Semantics.m @u2 @u3 @u4 @x5 @x6 @x7 @x8))
     (or
      (and
       (is-PulseCore.Semantics.Ret @x1)
       (= @u2 (PulseCore.Semantics.Ret_@0 @x1))
       (= @u3 (PulseCore.Semantics.Ret_@1 @x1))
       (= @u4 (PulseCore.Semantics.Ret_@2 @x1)))
      (and
       (is-PulseCore.Semantics.Act @x1)
       (= @u2 (PulseCore.Semantics.Act_@0 @x1))
       (= @u3 (PulseCore.Semantics.Act_@1 @x1))
       (= @u4 (PulseCore.Semantics.Act_@2 @x1)))
      (and
       (is-PulseCore.Semantics.Par @x1)
       (= @u2 (PulseCore.Semantics.Par_@0 @x1))
       (= @u3 (PulseCore.Semantics.Par_@1 @x1))
       (= @u4 (PulseCore.Semantics.Par_@2 @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (PulseCore.Semantics.m @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid fuel_guarded_inversion_PulseCore.Semantics.m))
  :named fuel_guarded_inversion_PulseCore.Semantics.m))
; inversion axiom
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (PulseCore.Semantics.state @u2))
     (and (is-PulseCore.Semantics.Mkstate @x1) (= @u2 (PulseCore.Semantics.Mkstate_@0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (PulseCore.Semantics.state @u2)))
    :qid fuel_guarded_inversion_PulseCore.Semantics.state))
  :named fuel_guarded_inversion_PulseCore.Semantics.state))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.timeless_slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,4-22,12); use=Pulse.Lib.Raise.fsti(22,4-22,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid function_token_typing_Pulse.Lib.Raise.raisable))
  :named function_token_typing_Pulse.Lib.Raise.raisable))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable_inst; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(31,4-31,17); use=Pulse.Lib.Raise.fsti(31,4-31,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable_inst @u0 @u1)
     (Pulse.Lib.Raise.raisable @u0 (U_max @u0 @u1)))
    :pattern ((Pulse.Lib.Raise.raisable_inst @u0 @u1))
    :qid function_token_typing_Pulse.Lib.Raise.raisable_inst))
  :named function_token_typing_Pulse.Lib.Raise.raisable_inst))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.budget; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(31,4-31,10); use=PulseCore.IndirectionTheorySep.fsti(31,4-31,10)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       PulseCore.IndirectionTheorySep.budget@tok
       Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129))
     ;; def=PulseCore.IndirectionTheorySep.fsti(31,4-31,10); use=PulseCore.IndirectionTheorySep.fsti(31,4-31,10)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT PulseCore.IndirectionTheorySep.budget@tok @x1)
        (PulseCore.IndirectionTheorySep.budget @x1))
       :pattern ((PulseCore.IndirectionTheorySep.budget @x1))
       :qid function_token_typing_PulseCore.IndirectionTheorySep.budget.1)))
    :pattern ((ApplyTT @x0 PulseCore.IndirectionTheorySep.budget@tok))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.budget))
  :named function_token_typing_PulseCore.IndirectionTheorySep.budget))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.full_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.full_mem
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.full_mem))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inames; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.inames (Tm_type U_zero))
  :named function_token_typing_PulseCore.IndirectionTheorySep.inames))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,4-99,10); use=PulseCore.IndirectionTheorySep.fsti(99,4-99,10)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.IndirectionTheorySep.interp@tok Tm_arrow_34cb5875502fd2b42a35436e470846cd))
     ;; def=PulseCore.IndirectionTheorySep.fsti(99,4-99,10); use=PulseCore.IndirectionTheorySep.fsti(99,4-99,10)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x1)
        (PulseCore.IndirectionTheorySep.interp @x1))
       :pattern ((PulseCore.IndirectionTheorySep.interp @x1))
       :qid function_token_typing_PulseCore.IndirectionTheorySep.interp.1)))
    :pattern ((ApplyTT @x0 PulseCore.IndirectionTheorySep.interp@tok))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.interp))
  :named function_token_typing_PulseCore.IndirectionTheorySep.interp))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.iref; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.iref (Tm_type U_zero))
  :named function_token_typing_PulseCore.IndirectionTheorySep.iref))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.mem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.mem))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_invariant; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(291,4-291,17); use=PulseCore.IndirectionTheorySep.fsti(291,4-291,17)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       PulseCore.IndirectionTheorySep.mem_invariant@tok
       Tm_arrow_cbb7ab7206853b2746a1685d10f384e1))
     ;; def=PulseCore.IndirectionTheorySep.fsti(291,4-291,17); use=PulseCore.IndirectionTheorySep.fsti(291,4-291,17)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.mem_invariant@tok @x1) @x2)
        (PulseCore.IndirectionTheorySep.mem_invariant @x1 @x2))
       :pattern ((PulseCore.IndirectionTheorySep.mem_invariant @x1 @x2))
       :qid function_token_typing_PulseCore.IndirectionTheorySep.mem_invariant.1)))
    :pattern ((ApplyTT @x0 PulseCore.IndirectionTheorySep.mem_invariant@tok))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.mem_invariant))
  :named function_token_typing_PulseCore.IndirectionTheorySep.mem_invariant))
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
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,4-60,8); use=PulseCore.IndirectionTheorySep.fsti(60,4-60,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.IndirectionTheorySep.star@tok Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
     ;; def=PulseCore.IndirectionTheorySep.fsti(60,4-60,8); use=PulseCore.IndirectionTheorySep.fsti(60,4-60,8)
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.timeless_mem
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.timeless_mem))
; function token typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics._eq; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType PulseCore.InstantiatedSemantics._eq Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664)
  :named function_token_typing_PulseCore.InstantiatedSemantics._eq))
; function token typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   PulseCore.InstantiatedSemantics.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.InstantiatedSemantics.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.mem))
  :named function_token_typing_PulseCore.MemoryAlt.mem))
; function token typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(57,2-57,8); use=PulseCore.Semantics.fst(57,2-57,8)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0)
     (Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304 @u0))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0))
    :qid function_token_typing_PulseCore.Semantics.__proj__Mkstate__item__budget))
  :named function_token_typing_PulseCore.Semantics.__proj__Mkstate__item__budget))
; function token typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__interp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(61,2-61,8); use=PulseCore.Semantics.fst(61,2-61,8)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0)
     (Tm_arrow_e78bfade9df6e59c144e6e6bc407b653 @u0))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0))
    :qid function_token_typing_PulseCore.Semantics.__proj__Mkstate__item__interp))
  :named function_token_typing_PulseCore.Semantics.__proj__Mkstate__item__interp))
; function token typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__invariant; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(62,2-62,11); use=PulseCore.Semantics.fst(62,2-62,11)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Semantics.__proj__Mkstate__item__invariant@tok @u0)
     (Tm_arrow_c48d805f0915885b4c0ef6025e6951f4 @u0))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__invariant@tok @u0))
    :qid function_token_typing_PulseCore.Semantics.__proj__Mkstate__item__invariant))
  :named function_token_typing_PulseCore.Semantics.__proj__Mkstate__item__invariant))
; function token typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(60,2-60,6); use=PulseCore.Semantics.fst(60,2-60,6)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0)
     (Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 @u0))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0))
    :qid function_token_typing_PulseCore.Semantics.__proj__Mkstate__item__star))
  :named function_token_typing_PulseCore.Semantics.__proj__Mkstate__item__star))
; haseq for Tm_refine_1817f777d5994383ef13cd5575240364
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2))))
    :qid haseqTm_refine_1817f777d5994383ef13cd5575240364))
  :named haseqTm_refine_1817f777d5994383ef13cd5575240364))
; haseq for Tm_refine_2da9f3b347459b65d2b2b88958ad0770
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x4 @x5))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named haseqTm_refine_2da9f3b347459b65d2b2b88958ad0770))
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
; haseq for Tm_refine_4871a9f243c2b399e673c52f0c177140
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_4871a9f243c2b399e673c52f0c177140))
   (Valid
    (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.slprop)))
  :named haseqTm_refine_4871a9f243c2b399e673c52f0c177140))
; haseq for Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(63,15-63,73); use=PulseCore.Semantics.fst(63,15-63,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4ca27cd3ef576660b458dcc2474cdfb7))
  :named haseqTm_refine_4ca27cd3ef576660b458dcc2474cdfb7))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.full_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e))
   (Valid
    (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
  :named haseqTm_refine_66e4dfc0cec9cf8d471e94db6f2e768e))
; haseq for Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664
;;; Fact-ids: Name PulseCore.InstantiatedSemantics._eq; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_6bd5f4fb06b26eea253f8ecb1ecde664))
; haseq for Tm_refine_76f79c571fd1c6934619552678badbcf
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_76f79c571fd1c6934619552678badbcf))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_76f79c571fd1c6934619552678badbcf))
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
; haseq for Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-78,26); use=PulseCore.IndirectionTheorySep.fsti(75,27-78,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.prop)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1))))
    :qid haseqTm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
  :named haseqTm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_9d7f3b20e568196355a7831f26eaf1a1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheorySep.fsti(79,18-79,45)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0))))
    :qid haseqTm_refine_9d7f3b20e568196355a7831f26eaf1a1))
  :named haseqTm_refine_9d7f3b20e568196355a7831f26eaf1a1))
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
; haseq for Tm_refine_bf59097bad3926d435ba6fbc6b23dd50
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)))
  :named haseqTm_refine_bf59097bad3926d435ba6fbc6b23dd50))
; haseq for Tm_refine_bfee3778b686fcf14598957384df16da
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheorySep.fsti(80,2-80,85)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1))))
    :qid haseqTm_refine_bfee3778b686fcf14598957384df16da))
  :named haseqTm_refine_bfee3778b686fcf14598957384df16da))
; haseq for Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))))
    :qid haseqTm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named haseqTm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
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
; interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,11-37,28); use=PulseCore.Semantics.fst(37,11-37,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x4) @x0) (ApplyTT (ApplyTT @x3 @x0) @x4)))
    :pattern ((ApplyTT (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
  :named interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
; interpretation_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,11-34,42); use=PulseCore.Semantics.fst(34,11-34,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51))
  :named interpretation_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51))
; interpretation_Tm_abs_3aa8170202737e077365ca2786b84e2b
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,13-34,42); use=PulseCore.Semantics.fst(34,13-34,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_3aa8170202737e077365ca2786b84e2b @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u2
      @x1
      (ApplyTT (ApplyTT @x3 @x4) (ApplyTT (ApplyTT @x3 @x5) @x0))
      (ApplyTT (ApplyTT @x3 (ApplyTT (ApplyTT @x3 @x4) @x5)) @x0)))
    :pattern ((ApplyTT (Tm_abs_3aa8170202737e077365ca2786b84e2b @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_3aa8170202737e077365ca2786b84e2b))
  :named interpretation_Tm_abs_3aa8170202737e077365ca2786b84e2b))
; interpretation_Tm_abs_403f7ffa43db7afe882f75e016abc4cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,9-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,9-97,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x1) @x0)
     (Prims.l_Forall
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.IndirectionTheorySep.mem
      (Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x1) @x0))
    :qid interpretation_Tm_abs_403f7ffa43db7afe882f75e016abc4cd))
  :named interpretation_Tm_abs_403f7ffa43db7afe882f75e016abc4cd))
; interpretation_Tm_abs_439291eb40d9ce9b18b4447b3a42943d
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(107,26-107,48); use=PulseCore.Semantics.fst(107,26-107,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_439291eb40d9ce9b18b4447b3a42943d @x1 @u2 @x3 @u4 @x5 @x6) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u2) @x3)
       (ApplyTT @x5 @x0))
      @x6))
    :pattern ((ApplyTT (Tm_abs_439291eb40d9ce9b18b4447b3a42943d @x1 @u2 @x3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_439291eb40d9ce9b18b4447b3a42943d))
  :named interpretation_Tm_abs_439291eb40d9ce9b18b4447b3a42943d))
; interpretation_Tm_abs_51d6c4fee5631aa69706cd69108fea55
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,13-34,42); use=PulseCore.Semantics.fst(34,13-34,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_3aa8170202737e077365ca2786b84e2b @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_51d6c4fee5631aa69706cd69108fea55))
  :named interpretation_Tm_abs_51d6c4fee5631aa69706cd69108fea55))
; interpretation_Tm_abs_5d661bc29de5f662578799836804c095
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.stt; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.Semantics.fst(67,29-67,35); use=PulseCore.Semantics.fst(67,25-67,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (=
     (ApplyTT (Tm_abs_5d661bc29de5f662578799836804c095 @x1 @u2) @x0)
     (PulseCore.Semantics.__proj__Mkstate__item__pred
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      (PulseCore.InstantiatedSemantics.state Dummy_value)))
    :pattern ((ApplyTT (Tm_abs_5d661bc29de5f662578799836804c095 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_5d661bc29de5f662578799836804c095))
  :named interpretation_Tm_abs_5d661bc29de5f662578799836804c095))
; interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,11-37,28); use=PulseCore.Semantics.fst(37,11-37,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397))
  :named interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397))
; interpretation_Tm_abs_707120434cfb363106752296fc3ff3b9
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_and
      (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x4) @x0) @x0)
      (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x0) @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_707120434cfb363106752296fc3ff3b9))
  :named interpretation_Tm_abs_707120434cfb363106752296fc3ff3b9))
; interpretation_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,9-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,9-97,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT @x1 @x2) (PulseCore.IndirectionTheorySep.disjoint @x2 @x0))
      (ApplyTT @x1 (PulseCore.IndirectionTheorySep.join @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c))
  :named interpretation_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c))
; interpretation_Tm_abs_98d2b5c72d6e9d2a217f21298096b281
;;; Fact-ids: Name PulseCore.Semantics.post; Namespace PulseCore.Semantics
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.Semantics.fst(67,25-67,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_98d2b5c72d6e9d2a217f21298096b281 @x1 @u2 @u3 @x4) @x0)
     (PulseCore.Semantics.__proj__Mkstate__item__pred @u2 @x4))
    :pattern ((ApplyTT (Tm_abs_98d2b5c72d6e9d2a217f21298096b281 @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_98d2b5c72d6e9d2a217f21298096b281))
  :named interpretation_Tm_abs_98d2b5c72d6e9d2a217f21298096b281))
; interpretation_Tm_abs_9d6e553e83c4aa6e53b943eb9151e741
;;; Fact-ids: Name PulseCore.Semantics.as_post; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(111,43-111,44); use=PulseCore.Semantics.fst(113,23-113,24)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term))
   (! (= (ApplyTT (Tm_abs_9d6e553e83c4aa6e53b943eb9151e741 @x1 @u2 @x3 @u4 @x5) @x0) @x5)
    :pattern ((ApplyTT (Tm_abs_9d6e553e83c4aa6e53b943eb9151e741 @x1 @u2 @x3 @u4 @x5) @x0))
    :qid interpretation_Tm_abs_9d6e553e83c4aa6e53b943eb9151e741))
  :named interpretation_Tm_abs_9d6e553e83c4aa6e53b943eb9151e741))
; interpretation_Tm_abs_a203691f351850021469775afca4b410
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(80,15-80,70); use=PulseCore.Semantics.fst(80,15-80,70)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a203691f351850021469775afca4b410 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_and
      (Prims.b2t
       (Prims.op_GreaterThan
        (ApplyTT (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u1) @x2) @x0)
        (BoxInt 0)))
      (ApplyTT
       (ApplyTT
        (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u1) @x2)
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u1) @x2) @x3)
         (ApplyTT @x4 @x0)))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_a203691f351850021469775afca4b410 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a203691f351850021469775afca4b410))
  :named interpretation_Tm_abs_a203691f351850021469775afca4b410))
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
; interpretation_Tm_abs_e97c535ebdea66bb674cbae04d3b7e10
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(81,20-81,94); use=PulseCore.Semantics.fst(81,20-81,94)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_e97c535ebdea66bb674cbae04d3b7e10 @u3 @x4 @x5 @u6 @x7 @x8) @x0) @x1)
      @x2)
     (Prims.l_and
      (Prims.b2t
       (Prims.op_LessThanOrEqual
        (Prims.op_Subtraction
         (ApplyTT (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u3) @x4) @x0)
         (ApplyTT (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u3) @x4) @x2))
        (BoxInt 1)))
      (ApplyTT
       (ApplyTT
        (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u3) @x4)
        (ApplyTT
         (ApplyTT
          (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u3) @x4)
          (ApplyTT @x7 @x1))
         (ApplyTT @x8 @x2)))
       @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_e97c535ebdea66bb674cbae04d3b7e10 @u3 @x4 @x5 @u6 @x7 @x8) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_e97c535ebdea66bb674cbae04d3b7e10))
  :named interpretation_Tm_abs_e97c535ebdea66bb674cbae04d3b7e10))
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
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! (and
   ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (PulseCore.Semantics.action@tok @u0 @u1))
     :pattern ((PulseCore.Semantics.action@tok @u0 @u1))
     :qid kinding_PulseCore.Semantics.action@tok))
   ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (PulseCore.Semantics.action@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (PulseCore.Semantics.action@tok @u0 @u1) @x2))
     :qid kinding_PulseCore.Semantics.action@tok.1))
   ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (PulseCore.Semantics.state @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (PulseCore.Semantics.action @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
     :pattern ((PulseCore.Semantics.action @u0 @u1 @x2 @x3))
     :qid kinding_PulseCore.Semantics.action@tok.2)))
  :named kinding_PulseCore.Semantics.action@tok))
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! (and
   ;; def=PulseCore.Semantics.fst(127,5-127,6); use=PulseCore.Semantics.fst(127,5-127,6)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
    (! (IsTotFun (PulseCore.Semantics.m@tok @u0 @u1 @u2))
     :pattern ((PulseCore.Semantics.m@tok @u0 @u1 @u2))
     :qid kinding_PulseCore.Semantics.m@tok))
   ;; def=PulseCore.Semantics.fst(127,5-127,6); use=PulseCore.Semantics.fst(127,5-127,6)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term))
    (! (IsTotFun (ApplyTT (PulseCore.Semantics.m@tok @u0 @u1 @u2) @x3))
     :pattern ((ApplyTT (PulseCore.Semantics.m@tok @u0 @u1 @u2) @x3))
     :qid kinding_PulseCore.Semantics.m@tok.1))
   ;; def=PulseCore.Semantics.fst(127,5-127,6); use=PulseCore.Semantics.fst(127,5-127,6)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (PulseCore.Semantics.m@tok @u0 @u1 @u2) @x3) @x4))
     :pattern ((ApplyTT (ApplyTT (PulseCore.Semantics.m@tok @u0 @u1 @u2) @x3) @x4))
     :qid kinding_PulseCore.Semantics.m@tok.2))
   ;; def=PulseCore.Semantics.fst(127,5-127,6); use=PulseCore.Semantics.fst(127,5-127,6)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (ApplyTT (PulseCore.Semantics.m@tok @u0 @u1 @u2) @x3) @x4) @x5))
     :pattern ((ApplyTT (ApplyTT (ApplyTT (PulseCore.Semantics.m@tok @u0 @u1 @u2) @x3) @x4) @x5))
     :qid kinding_PulseCore.Semantics.m@tok.3))
   ;; def=PulseCore.Semantics.fst(127,5-127,6); use=PulseCore.Semantics.fst(127,5-127,6)
   (forall
     ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x3 (PulseCore.Semantics.state @u0))
       (HasType @x4 (Tm_type @u1))
       (HasType @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x3))
       (HasType @x6 (PulseCore.Semantics.post @u0 @u1 @x3 @x4)))
      (HasType
       (PulseCore.Semantics.m @u0 @u1 @u2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max (U_max (U_succ @u1) @u0) (U_succ @u2)))))
     :pattern ((PulseCore.Semantics.m @u0 @u1 @u2 @x3 @x4 @x5 @x6))
     :qid kinding_PulseCore.Semantics.m@tok.4)))
  :named kinding_PulseCore.Semantics.m@tok))
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Semantics.state @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Semantics.state @u0))
    :qid kinding_PulseCore.Semantics.state@tok))
  :named kinding_PulseCore.Semantics.state@tok))
; kinding_Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(79,9-79,15); use=PulseCore.Semantics.fst(79,5-79,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe))
  :named kinding_Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe))
; kinding_Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-57,23); use=PulseCore.Semantics.fst(55,5-57,23)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304))
  :named kinding_Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304))
; kinding_Tm_arrow_21908728c1fd98e833474c735f756707
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(76,16-79,15); use=PulseCore.Semantics.fst(79,5-79,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_21908728c1fd98e833474c735f756707 @u0 @x1 @x2 @u3) (Tm_type (U_max @u3 @u0)))
    :pattern
     ((HasType (Tm_arrow_21908728c1fd98e833474c735f756707 @u0 @x1 @x2 @u3) (Tm_type (U_max @u3 @u0))))
    :qid kinding_Tm_arrow_21908728c1fd98e833474c735f756707))
  :named kinding_Tm_arrow_21908728c1fd98e833474c735f756707))
; kinding_Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(76,16-78,33); use=PulseCore.Semantics.fst(78,21-78,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1)))
    :pattern
     ((HasType (Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1))))
    :qid kinding_Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379))
  :named kinding_Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379))
; kinding_Tm_arrow_34cb5875502fd2b42a35436e470846cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_34cb5875502fd2b42a35436e470846cd
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_34cb5875502fd2b42a35436e470846cd))
; kinding_Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__invariant; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62))
  :named kinding_Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62))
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
; kinding_Tm_arrow_5c714bbec93ad99947468818d591a732
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-61,27); use=PulseCore.Semantics.fst(61,10-61,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_5c714bbec93ad99947468818d591a732 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_5c714bbec93ad99947468818d591a732 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_5c714bbec93ad99947468818d591a732))
  :named kinding_Tm_arrow_5c714bbec93ad99947468818d591a732))
; kinding_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927))
  :named kinding_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927))
; kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-58,6); use=PulseCore.Semantics.fst(62,13-62,22)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,30)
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
; kinding_Tm_arrow_9867f554613998bda643e2841f361941
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(105,10-107,49); use=PulseCore.Semantics.fst(105,10-107,49)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_9867f554613998bda643e2841f361941 @u0 @x1 @u2 @x3 @x4 @x5)
     (Tm_type (U_max @u2 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_9867f554613998bda643e2841f361941 @u0 @x1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max @u2 @u0))))
    :qid kinding_Tm_arrow_9867f554613998bda643e2841f361941))
  :named kinding_Tm_arrow_9867f554613998bda643e2841f361941))
; kinding_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
; kinding_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(127,12-132,23); use=PulseCore.Semantics.fst(127,12-132,23)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845 @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u1) (U_succ @u0)) (U_succ @u2))))
    :pattern
     ((HasType
       (Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845 @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u1) (U_succ @u0)) (U_succ @u2)))))
    :qid kinding_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845))
  :named kinding_Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845))
; kinding_Tm_arrow_c48d805f0915885b4c0ef6025e6951f4
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__invariant; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c48d805f0915885b4c0ef6025e6951f4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c48d805f0915885b4c0ef6025e6951f4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c48d805f0915885b4c0ef6025e6951f4))
  :named kinding_Tm_arrow_c48d805f0915885b4c0ef6025e6951f4))
; kinding_Tm_arrow_cbb7ab7206853b2746a1685d10f384e1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_invariant; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_cbb7ab7206853b2746a1685d10f384e1
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_cbb7ab7206853b2746a1685d10f384e1))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,17-33,18); use=PulseCore.Semantics.fst(33,23-33,34)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
  :named kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
; kinding_Tm_arrow_e78bfade9df6e59c144e6e6bc407b653
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__interp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-61,27); use=PulseCore.Semantics.fst(55,5-61,27)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e78bfade9df6e59c144e6e6bc407b653 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e78bfade9df6e59c144e6e6bc407b653 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e78bfade9df6e59c144e6e6bc407b653))
  :named kinding_Tm_arrow_e78bfade9df6e59c144e6e6bc407b653))
; kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x1 @x2 @u3 @x4 @x5)
     (Tm_type (U_max @u3 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x1 @x2 @u3 @x4 @x5)
       (Tm_type (U_max @u3 @u0))))
    :qid kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
  :named kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_ec3e994bdc546940e36859549984c665
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(61,18-61,44); use=PulseCore.IndirectionTheorySep.fsti(61,33-61,44)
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
; kinding_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.is_full; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
; kinding_Tm_arrow_f07461e28a890c2e4de09153f332cd5b
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_f07461e28a890c2e4de09153f332cd5b @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_f07461e28a890c2e4de09153f332cd5b @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_f07461e28a890c2e4de09153f332cd5b))
  :named kinding_Tm_arrow_f07461e28a890c2e4de09153f332cd5b))
; kinding_Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__interp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-61,27); use=PulseCore.Semantics.fst(55,5-61,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a))
  :named kinding_Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a))
; kinding_Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.stt; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(85,9-85,10); use=PulseCore.InstantiatedSemantics.fst(89,36-89,51)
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
; kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.rewrite_eq; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; kinding_Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.budget; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129))
; kinding_Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-57,23); use=PulseCore.Semantics.fst(57,10-57,23)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd))
  :named kinding_Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd))
; kinding_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-57,23); use=PulseCore.Semantics.fst(55,5-57,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449))
  :named kinding_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449))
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
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,2-34,42); use=PulseCore.Semantics.fst(34,2-34,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u0 @x2)))
     ;; def=PulseCore.Semantics.fst(34,2-34,42); use=PulseCore.Semantics.fst(34,2-34,42)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=PulseCore.Semantics.fst(34,16-34,42); use=PulseCore.Semantics.fst(34,16-34,42)
        (=
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)))
       :qid l_quant_interp_239fac86083b2c62b9fbec9f9dee8fac.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u0 @x2))))
    :qid l_quant_interp_239fac86083b2c62b9fbec9f9dee8fac))
  :named l_quant_interp_239fac86083b2c62b9fbec9f9dee8fac))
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
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u0 @x2 @x3)))
     ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=PulseCore.Semantics.fst(40,12-40,36); use=PulseCore.Semantics.fst(40,12-40,36)
        (and
         ;; def=PulseCore.Semantics.fst(40,12-40,22); use=PulseCore.Semantics.fst(40,12-40,22)
         (= (ApplyTT (ApplyTT @x2 @x3) @x4) @x4)
         ;; def=PulseCore.Semantics.fst(40,26-40,36); use=PulseCore.Semantics.fst(40,26-40,36)
         (= (ApplyTT (ApplyTT @x2 @x4) @x3) @x4)))
       :qid l_quant_interp_e8d56ab26cb101250b0ad1ecd25de3bd.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_e8d56ab26cb101250b0ad1ecd25de3bd))
  :named l_quant_interp_e8d56ab26cb101250b0ad1ecd25de3bd))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,2-37,28); use=PulseCore.Semantics.fst(37,2-37,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2)))
     ;; def=PulseCore.Semantics.fst(37,2-37,28); use=PulseCore.Semantics.fst(37,2-37,28)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=PulseCore.Semantics.fst(37,14-37,28); use=PulseCore.Semantics.fst(37,14-37,28)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2))))
    :qid l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe))
  :named l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,2-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,2-97,63)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       PulseCore.IndirectionTheorySep.mem
       (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0)))
     ;; def=PulseCore.IndirectionTheorySep.fsti(97,2-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,2-97,63)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 PulseCore.IndirectionTheorySep.mem)
         (HasType @x2 PulseCore.IndirectionTheorySep.mem)
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,22-97,26); use=PulseCore.IndirectionTheorySep.fsti(97,22-97,26)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fsti(97,22-97,26); use=PulseCore.IndirectionTheorySep.fsti(97,22-97,26)
          (ApplyTT @x0 @x1))
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,30-97,44); use=PulseCore.IndirectionTheorySep.fsti(97,30-97,44)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fsti(97,30-97,44); use=PulseCore.IndirectionTheorySep.fsti(97,30-97,44)
          (PulseCore.IndirectionTheorySep.disjoint @x1 @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(97,49-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,49-97,63)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,49-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,49-97,63)
         (ApplyTT @x0 (PulseCore.IndirectionTheorySep.join @x1 @x2))))
       :qid l_quant_interp_ff05b162c7b4f7df1e87e8cc0f109995.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem
        (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0))))
    :qid l_quant_interp_ff05b162c7b4f7df1e87e8cc0f109995))
  :named l_quant_interp_ff05b162c7b4f7df1e87e8cc0f109995))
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
; Lemma: Pulse.Lib.Core.timeless_on
;;; Fact-ids: Name Pulse.Lib.Core.timeless_on; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fst(202,4-202,15)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fst(202,4-202,15)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fst(202,4-202,15)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fst(202,4-202,15)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_on))
  :named lemma_Pulse.Lib.Core.timeless_on))
; Lemma: Pulse.Lib.Core.timeless_star
;;; Fact-ids: Name Pulse.Lib.Core.timeless_star; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fst(45,4-45,17)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fst(45,4-45,17)
       (Pulse.Lib.Core.timeless @x0))
      ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fst(45,4-45,17)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fst(45,4-45,17)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fst(45,4-45,17)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fst(45,4-45,17)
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
; Typing for non-total arrows
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(136,7-138,40); use=PulseCore.Semantics.fst(138,11-138,40)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.Semantics.fst(136,7-138,40); use=PulseCore.Semantics.fst(138,11-138,40)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (PulseCore.Semantics.state @u1))
        (HasType @x5 (Tm_type @u2))
        (HasType @x6 (PulseCore.Semantics.action @u1 @u0 @x4 @x3))
        (HasType @x7 (PulseCore.Semantics.post @u1 @u2 @x4 @x5)))
       (HasType
        (Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a))
  :named non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a))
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
;;; Fact-ids: Name PulseCore.Semantics.__proj__Act__item__k; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-138,40); use=PulseCore.Semantics.fst(133,4-138,40)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.Semantics.fst(133,4-138,40); use=PulseCore.Semantics.fst(133,4-138,40)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (PulseCore.Semantics.state @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x3))
        (HasType @x6 (PulseCore.Semantics.post @u0 @u1 @x3 @x4))
        (HasType @x7 (Tm_refine_0d9045a140507851cf3260e4f727453c @u0 @u1 @u2 @x3 @x4 @x5 @x6)))
       (HasType
        (Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813))
  :named non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813))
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
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.hide_div; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(122,30-122,57); use=PulseCore.InstantiatedSemantics.fst(138,4-138,12)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.InstantiatedSemantics.fsti(122,30-122,57); use=PulseCore.InstantiatedSemantics.fst(138,4-138,12)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 PulseCore.IndirectionTheorySep.slprop)
        (HasType @x3 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_404853dcb488496ddc71066f94b34500 @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_404853dcb488496ddc71066f94b34500 @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_404853dcb488496ddc71066f94b34500.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_404853dcb488496ddc71066f94b34500))
  :named non_total_function_typing_Non_total_Tm_arrow_404853dcb488496ddc71066f94b34500))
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
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.lower; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(84,11-84,37); use=PulseCore.InstantiatedSemantics.fst(84,33-84,45)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.InstantiatedSemantics.fst(84,11-84,37); use=PulseCore.InstantiatedSemantics.fst(84,33-84,45)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a))
  :named non_total_function_typing_Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a))
; Typing for non-total arrows
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.bind; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(52,8-59,48); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(59,12-59,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(52,8-59,48); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(59,12-59,48)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (HasType @x6 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x3 @u1 @x4 @u0))
        (HasType @x7 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x3 @u1 @u2 @x4 @x5 @u0)))
       (HasType
        (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6))
  :named non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6))
; Typing for non-total arrows
;;; Fact-ids: Name Pulse.Lib.Core.hide_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fst(155,4-155,12)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fst(155,4-155,12)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 Pulse.Lib.Core.slprop)
        (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_9c12ea1d64ed193aa0b548c84e1c8d38 @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_9c12ea1d64ed193aa0b548c84e1c8d38 @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_9c12ea1d64ed193aa0b548c84e1c8d38.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_9c12ea1d64ed193aa0b548c84e1c8d38))
  :named non_total_function_typing_Non_total_Tm_arrow_9c12ea1d64ed193aa0b548c84e1c8d38))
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
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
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
; Projector equation
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkaction__item__pre; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(102,2-102,5); use=PulseCore.Semantics.fst(102,2-102,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkaction__item__pre @u0 @u1 @x2 @x3 @x4)
     (PulseCore.Semantics.Mkaction_@pre @x4))
    :pattern ((PulseCore.Semantics.__proj__Mkaction__item__pre @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_PulseCore.Semantics.Mkaction_@pre))
  :named proj_equation_PulseCore.Semantics.Mkaction_@pre))
; Projector equation
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(57,2-57,8); use=PulseCore.Semantics.fst(57,2-57,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1)
     (PulseCore.Semantics.Mkstate_@budget @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1))
    :qid proj_equation_PulseCore.Semantics.Mkstate_@budget))
  :named proj_equation_PulseCore.Semantics.Mkstate_@budget))
; Projector equation
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__emp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(59,2-59,5); use=PulseCore.Semantics.fst(59,2-59,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__emp @u0 @x1)
     (PulseCore.Semantics.Mkstate_@emp @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__emp @u0 @x1))
    :qid proj_equation_PulseCore.Semantics.Mkstate_@emp))
  :named proj_equation_PulseCore.Semantics.Mkstate_@emp))
; Projector equation
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__interp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(61,2-61,8); use=PulseCore.Semantics.fst(61,2-61,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1)
     (PulseCore.Semantics.Mkstate_@interp @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1))
    :qid proj_equation_PulseCore.Semantics.Mkstate_@interp))
  :named proj_equation_PulseCore.Semantics.Mkstate_@interp))
; Projector equation
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__invariant; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(62,2-62,11); use=PulseCore.Semantics.fst(62,2-62,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1)
     (PulseCore.Semantics.Mkstate_@invariant @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1))
    :qid proj_equation_PulseCore.Semantics.Mkstate_@invariant))
  :named proj_equation_PulseCore.Semantics.Mkstate_@invariant))
; Projector equation
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__pred; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(58,2-58,6); use=PulseCore.Semantics.fst(58,2-58,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x1)
     (PulseCore.Semantics.Mkstate_@pred @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x1))
    :qid proj_equation_PulseCore.Semantics.Mkstate_@pred))
  :named proj_equation_PulseCore.Semantics.Mkstate_@pred))
; Projector equation
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__s; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-56,3); use=PulseCore.Semantics.fst(56,2-56,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Semantics.__proj__Mkstate__item__s @u0 @x1) (PulseCore.Semantics.Mkstate_@s @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__s @u0 @x1))
    :qid proj_equation_PulseCore.Semantics.Mkstate_@s))
  :named proj_equation_PulseCore.Semantics.Mkstate_@s))
; Projector equation
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(60,2-60,6); use=PulseCore.Semantics.fst(60,2-60,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1)
     (PulseCore.Semantics.Mkstate_@star @x1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
    :qid proj_equation_PulseCore.Semantics.Mkstate_@star))
  :named proj_equation_PulseCore.Semantics.Mkstate_@star))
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
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (PulseCore.Semantics.Act_@0 (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Act_@0))
  :named projection_inverse_PulseCore.Semantics.Act_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (PulseCore.Semantics.Act_@1 (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Act_@1))
  :named projection_inverse_PulseCore.Semantics.Act_@1))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (PulseCore.Semantics.Act_@2 (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Act_@2))
  :named projection_inverse_PulseCore.Semantics.Act_@2))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (PulseCore.Semantics.Act_@a (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Act_@a))
  :named projection_inverse_PulseCore.Semantics.Act_@a))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (PulseCore.Semantics.Act_@b (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Act_@b))
  :named projection_inverse_PulseCore.Semantics.Act_@b))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (PulseCore.Semantics.Act_@f (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Act_@f))
  :named projection_inverse_PulseCore.Semantics.Act_@f))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (PulseCore.Semantics.Act_@k (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Act_@k))
  :named projection_inverse_PulseCore.Semantics.Act_@k))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (PulseCore.Semantics.Act_@post (PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((PulseCore.Semantics.Act @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Act_@post))
  :named projection_inverse_PulseCore.Semantics.Act_@post))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Semantics.Mkaction_@0 (PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     @u0)
    :pattern ((PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Mkaction_@0))
  :named projection_inverse_PulseCore.Semantics.Mkaction_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Semantics.Mkaction_@1 (PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     @u1)
    :pattern ((PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Mkaction_@1))
  :named projection_inverse_PulseCore.Semantics.Mkaction_@1))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Semantics.Mkaction_@post (PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     @x5)
    :pattern ((PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Mkaction_@post))
  :named projection_inverse_PulseCore.Semantics.Mkaction_@post))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Semantics.Mkaction_@pre (PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     @x4)
    :pattern ((PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Mkaction_@pre))
  :named projection_inverse_PulseCore.Semantics.Mkaction_@pre))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Semantics.Mkaction_@step (PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     @x6)
    :pattern ((PulseCore.Semantics.Mkaction @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Mkaction_@step))
  :named projection_inverse_PulseCore.Semantics.Mkaction_@step))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@0
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@0))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@budget
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x2)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@budget))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@budget))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@emp
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@emp))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@emp))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@interp
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@interp))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@interp))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@invariant
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@invariant))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@invariant))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@laws
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@laws))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@laws))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@pred
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@pred))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@pred))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@s
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x1)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@s))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@s))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (PulseCore.Semantics.Mkstate_@star
      (PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((PulseCore.Semantics.Mkstate @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_PulseCore.Semantics.Mkstate_@star))
  :named projection_inverse_PulseCore.Semantics.Mkstate_@star))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@0 (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @u0)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@0))
  :named projection_inverse_PulseCore.Semantics.Par_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@1 (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @u1)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@1))
  :named projection_inverse_PulseCore.Semantics.Par_@1))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@2 (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @u2)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@2))
  :named projection_inverse_PulseCore.Semantics.Par_@2))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@a (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @x6)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@a))
  :named projection_inverse_PulseCore.Semantics.Par_@a))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@k (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @x9)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@k))
  :named projection_inverse_PulseCore.Semantics.Par_@k))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@m0 (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @x5)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@m0))
  :named projection_inverse_PulseCore.Semantics.Par_@m0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@post
      (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @x8)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@post))
  :named projection_inverse_PulseCore.Semantics.Par_@post))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@pre (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @x7)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@pre))
  :named projection_inverse_PulseCore.Semantics.Par_@pre))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
   (! (=
     (PulseCore.Semantics.Par_@pre0
      (PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     @x4)
    :pattern ((PulseCore.Semantics.Par @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid projection_inverse_PulseCore.Semantics.Par_@pre0))
  :named projection_inverse_PulseCore.Semantics.Par_@pre0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (PulseCore.Semantics.Ret_@0 (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)) @u0)
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Ret_@0))
  :named projection_inverse_PulseCore.Semantics.Ret_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (PulseCore.Semantics.Ret_@1 (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)) @u1)
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Ret_@1))
  :named projection_inverse_PulseCore.Semantics.Ret_@1))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (PulseCore.Semantics.Ret_@2 (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)) @u2)
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Ret_@2))
  :named projection_inverse_PulseCore.Semantics.Ret_@2))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (PulseCore.Semantics.Ret_@a (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)) @x4)
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Ret_@a))
  :named projection_inverse_PulseCore.Semantics.Ret_@a))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (PulseCore.Semantics.Ret_@post (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)) @x5)
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Ret_@post))
  :named projection_inverse_PulseCore.Semantics.Ret_@post))
; Projection inverse
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (PulseCore.Semantics.Ret_@x (PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6)) @x6)
    :pattern ((PulseCore.Semantics.Ret @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_PulseCore.Semantics.Ret_@x))
  :named projection_inverse_PulseCore.Semantics.Ret_@x))
; refinement_interpretation
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
      (Valid
       ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
       (ApplyTT @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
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
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x6 @x7))
      ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fsti(31,12-31,33)
      (Valid
       ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fsti(31,12-31,33)
       (ApplyTT
        (ApplyTT
         (ApplyTT @x4 @x5)
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u2 @u3 @x6 @x7 @x1))
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u2 @u3 @x6 @x7 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named refinement_interpretation_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(241,21-241,46); use=PulseCore.IndirectionTheorySep.fsti(241,21-241,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4871a9f243c2b399e673c52f0c177140)
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.slprop)
      ;; def=PulseCore.IndirectionTheorySep.fsti(241,33-241,43); use=PulseCore.IndirectionTheorySep.fsti(241,33-241,43)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(241,33-241,43); use=PulseCore.IndirectionTheorySep.fsti(241,33-241,43)
       (PulseCore.IndirectionTheorySep.timeless @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4871a9f243c2b399e673c52f0c177140))
    :qid refinement_interpretation_Tm_refine_4871a9f243c2b399e673c52f0c177140))
  :named refinement_interpretation_Tm_refine_4871a9f243c2b399e673c52f0c177140))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(63,15-63,73); use=PulseCore.Semantics.fst(63,15-63,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Semantics.fst(63,16-63,32); use=PulseCore.Semantics.fst(63,16-63,32)
      (Valid
       ;; def=PulseCore.Semantics.fst(63,16-63,32); use=PulseCore.Semantics.fst(63,16-63,32)
       (PulseCore.Semantics.associative @u2 @x3 @x4))
      ;; def=PulseCore.Semantics.fst(63,36-63,52); use=PulseCore.Semantics.fst(63,36-63,52)
      (Valid
       ;; def=PulseCore.Semantics.fst(63,36-63,52); use=PulseCore.Semantics.fst(63,36-63,52)
       (PulseCore.Semantics.commutative @u2 @x3 @x4))
      ;; def=PulseCore.Semantics.fst(63,56-63,72); use=PulseCore.Semantics.fst(63,56-63,72)
      (Valid
       ;; def=PulseCore.Semantics.fst(63,56-63,72); use=PulseCore.Semantics.fst(63,56-63,72)
       (PulseCore.Semantics.is_unit @u2 @x3 @x5 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7))
  :named refinement_interpretation_Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.full_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(56,15-56,35); use=PulseCore.IndirectionTheorySep.fsti(56,15-56,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e)
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(56,23-56,32); use=PulseCore.IndirectionTheorySep.fsti(56,23-56,32)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(56,23-56,32); use=PulseCore.IndirectionTheorySep.fsti(56,23-56,32)
       (PulseCore.IndirectionTheorySep.is_full @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e))
    :qid refinement_interpretation_Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e))
  :named refinement_interpretation_Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.InstantiatedSemantics._eq; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(45,17-45,39); use=PulseCore.InstantiatedSemantics.fst(45,17-45,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.InstantiatedSemantics.fst(45,17-45,39); use=PulseCore.InstantiatedSemantics.fst(45,17-45,39)
      (=
       PulseCore.IndirectionTheorySep.slprop
       (PulseCore.Semantics.__proj__Mkstate__item__pred
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (PulseCore.InstantiatedSemantics.state Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664))
    :qid refinement_interpretation_Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664))
  :named refinement_interpretation_Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(69,4-71,20); use=PulseCore.IndirectionTheorySep.fsti(69,4-71,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_76f79c571fd1c6934619552678badbcf)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fsti(69,4-69,20); use=PulseCore.IndirectionTheorySep.fsti(69,4-69,20)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(69,4-69,20); use=PulseCore.IndirectionTheorySep.fsti(69,4-69,20)
       (PulseCore.Semantics.associative
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.slprop
        PulseCore.IndirectionTheorySep.star@tok))
      ;; def=PulseCore.IndirectionTheorySep.fsti(70,4-70,20); use=PulseCore.IndirectionTheorySep.fsti(70,4-70,20)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(70,4-70,20); use=PulseCore.IndirectionTheorySep.fsti(70,4-70,20)
       (PulseCore.Semantics.commutative
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.slprop
        PulseCore.IndirectionTheorySep.star@tok))
      ;; def=PulseCore.IndirectionTheorySep.fsti(71,4-71,20); use=PulseCore.IndirectionTheorySep.fsti(71,4-71,20)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(71,4-71,20); use=PulseCore.IndirectionTheorySep.fsti(71,4-71,20)
       (PulseCore.Semantics.is_unit
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.slprop
        (PulseCore.IndirectionTheorySep.emp Dummy_value)
        PulseCore.IndirectionTheorySep.star@tok))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_76f79c571fd1c6934619552678badbcf))
    :qid refinement_interpretation_Tm_refine_76f79c571fd1c6934619552678badbcf))
  :named refinement_interpretation_Tm_refine_76f79c571fd1c6934619552678badbcf))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-78,26); use=PulseCore.IndirectionTheorySep.fsti(75,27-78,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.prop)
      ;; def=PulseCore.IndirectionTheorySep.fsti(75,36-78,24); use=PulseCore.IndirectionTheorySep.fsti(75,36-78,24)
      (implies
       ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-75,28); use=PulseCore.IndirectionTheorySep.fsti(75,36-75,37)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-75,28); use=PulseCore.IndirectionTheorySep.fsti(75,36-75,37)
        @x1)
       ;; def=PulseCore.IndirectionTheorySep.fsti(76,4-78,24); use=PulseCore.IndirectionTheorySep.fsti(76,4-78,24)
       (and
        ;; def=PulseCore.IndirectionTheorySep.fsti(76,4-76,60); use=PulseCore.IndirectionTheorySep.fsti(76,4-76,60)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(76,4-76,60); use=PulseCore.IndirectionTheorySep.fsti(76,4-76,60)
         (PulseCore.BaseHeapSig.disjoint_mem
          (U_succ (U_succ (U_succ U_zero)))
          (PulseCore.IndirectionTheorySep.timeless_mem_of @x2)
          (PulseCore.IndirectionTheorySep.timeless_mem_of @x3)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(77,4-77,36); use=PulseCore.IndirectionTheorySep.fsti(77,4-77,36)
        (=
         (PulseCore.IndirectionTheorySep.current_loc @x2)
         (PulseCore.IndirectionTheorySep.current_loc @x3))
        ;; def=PulseCore.IndirectionTheorySep.fsti(78,4-78,24); use=PulseCore.IndirectionTheorySep.fsti(78,4-78,24)
        (= (PulseCore.IndirectionTheorySep.level @x2) (PulseCore.IndirectionTheorySep.level @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
  :named refinement_interpretation_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheorySep.fsti(79,18-79,45)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheorySep.fsti(79,28-79,42)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheorySep.fsti(79,28-79,42)
       (PulseCore.IndirectionTheorySep.disjoint @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x2)))
    :qid refinement_interpretation_Tm_refine_9d7f3b20e568196355a7831f26eaf1a1))
  :named refinement_interpretation_Tm_refine_9d7f3b20e568196355a7831f26eaf1a1))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,24-99,58); use=PulseCore.IndirectionTheorySep.fsti(99,24-99,58)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_bf59097bad3926d435ba6fbc6b23dd50)
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
      ;; def=PulseCore.IndirectionTheorySep.fsti(99,43-99,56); use=PulseCore.IndirectionTheorySep.fsti(99,43-99,56)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(99,43-99,56); use=PulseCore.IndirectionTheorySep.fsti(99,43-99,56)
       (PulseCore.IndirectionTheorySep.affine_prop @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
    :qid refinement_interpretation_Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
  :named refinement_interpretation_Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheorySep.fsti(80,2-80,85)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bfee3778b686fcf14598957384df16da @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(80,10-80,83); use=PulseCore.IndirectionTheorySep.fsti(80,10-80,83)
      (=
       (PulseCore.IndirectionTheorySep.timeless_mem_of @x1)
       (PulseCore.BaseHeapSig.join_mem
        (U_succ (U_succ (U_succ U_zero)))
        (PulseCore.IndirectionTheorySep.timeless_mem_of @x2)
        (PulseCore.IndirectionTheorySep.timeless_mem_of @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bfee3778b686fcf14598957384df16da @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bfee3778b686fcf14598957384df16da))
  :named refinement_interpretation_Tm_refine_bfee3778b686fcf14598957384df16da))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.Raise.fsti(22,25-22,52)
      (Valid
       ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.Raise.fsti(22,25-22,52)
       (FStar.Nonempty.nonempty (U_max (U_succ @u2) (U_succ @u3)) (Tm_type (U_max @u2 @u3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named refinement_interpretation_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement kinding
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named refinement_kinding_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_refine_4871a9f243c2b399e673c52f0c177140
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_4871a9f243c2b399e673c52f0c177140))
; refinement kinding
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(63,15-63,73); use=PulseCore.Semantics.fst(63,15-63,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7))
  :named refinement_kinding_Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.full_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e))
; refinement kinding
;;; Fact-ids: Name PulseCore.InstantiatedSemantics._eq; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType Tm_refine_76f79c571fd1c6934619552678badbcf (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_76f79c571fd1c6934619552678badbcf))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_refine_871d4c483a400b90d0aaa19c61422280
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-78,26); use=PulseCore.IndirectionTheorySep.fsti(75,27-78,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
  :named refinement_kinding_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheorySep.fsti(79,18-79,45)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_9d7f3b20e568196355a7831f26eaf1a1))
  :named refinement_kinding_Tm_refine_9d7f3b20e568196355a7831f26eaf1a1))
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
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_refine_bf59097bad3926d435ba6fbc6b23dd50
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheorySep.fsti(80,2-80,85)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_bfee3778b686fcf14598957384df16da))
  :named refinement_kinding_Tm_refine_bfee3778b686fcf14598957384df16da))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named refinement_kinding_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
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
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-133,7); use=PulseCore.Semantics.fst(133,4-133,7)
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
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x10 @x11 @x12 @x13))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Act @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x10 @x11 @x12 @x13)))
    :qid subterm_ordering_PulseCore.Semantics.Act))
  :named subterm_ordering_PulseCore.Semantics.Act))
; subterm ordering
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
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
      (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (PulseCore.Semantics.action @u1 @u2 @x8 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Mkaction @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (PulseCore.Semantics.action @u1 @u2 @x8 @x9)))
    :qid subterm_ordering_PulseCore.Semantics.Mkaction))
  :named subterm_ordering_PulseCore.Semantics.Mkaction))
; subterm ordering
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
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
      (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (PulseCore.Semantics.state @u1))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Mkstate @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (PulseCore.Semantics.state @u1)))
    :qid subterm_ordering_PulseCore.Semantics.Mkstate))
  :named subterm_ordering_PulseCore.Semantics.Mkstate))
; subterm ordering
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(140,4-140,7); use=PulseCore.Semantics.fst(140,4-140,7)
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
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x11 @x12 @x13 @x14))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x10
        (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Par @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x11 @x12 @x13 @x14)))
    :qid subterm_ordering_PulseCore.Semantics.Par))
  :named subterm_ordering_PulseCore.Semantics.Par))
; subterm ordering
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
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
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)
      (PulseCore.Semantics.m @u1 @u2 @u3 @x8 @x9 @x10 @x11))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Semantics.Ret @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (PulseCore.Semantics.m @u1 @u2 @u3 @x8 @x9 @x10 @x11)))
    :qid subterm_ordering_PulseCore.Semantics.Ret))
  :named subterm_ordering_PulseCore.Semantics.Ret))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.budget; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(31,4-31,10); use=PulseCore.IndirectionTheorySep.fsti(31,4-31,10)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.IndirectionTheorySep.budget@tok @x0)
     (PulseCore.IndirectionTheorySep.budget @x0))
    :pattern ((ApplyTT PulseCore.IndirectionTheorySep.budget@tok @x0))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.budget))
  :named token_correspondence_PulseCore.IndirectionTheorySep.budget))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,4-99,10); use=PulseCore.IndirectionTheorySep.fsti(99,4-99,10)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x0)
     (PulseCore.IndirectionTheorySep.interp @x0))
    :pattern ((ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x0))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.interp))
  :named token_correspondence_PulseCore.IndirectionTheorySep.interp))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_invariant; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(291,4-291,17); use=PulseCore.IndirectionTheorySep.fsti(291,4-291,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.mem_invariant@tok @x0) @x1)
     (PulseCore.IndirectionTheorySep.mem_invariant @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.mem_invariant@tok @x0) @x1))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.mem_invariant))
  :named token_correspondence_PulseCore.IndirectionTheorySep.mem_invariant))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,4-60,8); use=PulseCore.IndirectionTheorySep.fsti(60,4-60,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0) @x1)
     (PulseCore.IndirectionTheorySep.star @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0) @x1))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.star))
  :named token_correspondence_PulseCore.IndirectionTheorySep.star))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(57,2-57,8); use=PulseCore.Semantics.fst(57,2-57,8)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Semantics.fst(57,2-57,8); use=PulseCore.Semantics.fst(57,2-57,8)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0) @x1)
       (PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1))
      :pattern ((ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0) @x1))
      :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1))
      :qid token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__budget.1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget@tok @u0))
    :qid token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__budget))
  :named token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__budget))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__interp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(61,2-61,8); use=PulseCore.Semantics.fst(61,2-61,8)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Semantics.fst(61,2-61,8); use=PulseCore.Semantics.fst(61,2-61,8)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0) @x1)
       (PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1))
      :pattern ((ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0) @x1))
      :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1))
      :qid token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__interp.1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp@tok @u0))
    :qid token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__interp))
  :named token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__interp))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__invariant; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(62,2-62,11); use=PulseCore.Semantics.fst(62,2-62,11)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Semantics.fst(62,2-62,11); use=PulseCore.Semantics.fst(62,2-62,11)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__invariant@tok @u0) @x1)
       (PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1))
      :pattern ((ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__invariant@tok @u0) @x1))
      :pattern ((PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1))
      :qid token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__invariant.1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__invariant@tok @u0))
    :qid token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__invariant))
  :named token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__invariant))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(60,2-60,6); use=PulseCore.Semantics.fst(60,2-60,6)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Semantics.fst(60,2-60,6); use=PulseCore.Semantics.fst(60,2-60,6)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0) @x1)
       (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
      :pattern ((ApplyTT (PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0) @x1))
      :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
      :qid token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__star.1))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star@tok @u0))
    :qid token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__star))
  :named token_correspondence_PulseCore.Semantics.__proj__Mkstate__item__star))
; name-token correspondence
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(101,5-101,11); use=PulseCore.Semantics.fst(101,5-101,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (PulseCore.Semantics.action@tok @u0 @u1) @x2) @x3)
     (PulseCore.Semantics.action @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (PulseCore.Semantics.action@tok @u0 @u1) @x2) @x3))
    :pattern ((PulseCore.Semantics.action @u0 @u1 @x2 @x3))
    :qid token_correspondence_PulseCore.Semantics.action@tok))
  :named token_correspondence_PulseCore.Semantics.action@tok))
; name-token correspondence
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(127,5-127,6); use=PulseCore.Semantics.fst(127,5-127,6)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Semantics.m@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
     (PulseCore.Semantics.m @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Semantics.m@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6))
    :pattern ((PulseCore.Semantics.m @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid token_correspondence_PulseCore.Semantics.m@tok))
  :named token_correspondence_PulseCore.Semantics.m@tok))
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
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(18,4-18,12); use=FStar.Nonempty.fsti(18,4-18,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Nonempty.nonempty @u0 @x1) Prims.prop))
    :pattern ((FStar.Nonempty.nonempty @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty))
  :named typing_FStar.Nonempty.nonempty))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(40,4-40,7); use=Pulse.Lib.Core.fst(40,4-40,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.loc; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(193,4-193,7); use=Pulse.Lib.Core.fst(193,4-193,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     (HasType (Pulse.Lib.Core.loc @x0) Pulse.Lib.Core.timeless_slprop))
    :pattern ((Pulse.Lib.Core.loc @x0))
    :qid typing_Pulse.Lib.Core.loc))
  :named typing_Pulse.Lib.Core.loc))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(198,4-198,6); use=Pulse.Lib.Core.fst(198,4-198,6)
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
 (! ;; def=Pulse.Lib.Core.fst(44,4-44,16); use=Pulse.Lib.Core.fst(44,4-44,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.op_Star_Star @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid typing_Pulse.Lib.Core.op_Star_Star))
  :named typing_Pulse.Lib.Core.op_Star_Star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.stt_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(148,4-148,11); use=Pulse.Lib.Core.fst(148,4-148,11)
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(38,4-38,12); use=Pulse.Lib.Core.fst(38,4-38,12)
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.timeless_slprop))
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
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,4-22,12); use=Pulse.Lib.Raise.fsti(22,4-22,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid typing_Pulse.Lib.Raise.raisable))
  :named typing_Pulse.Lib.Raise.raisable))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable_inst; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(31,4-31,17); use=Pulse.Lib.Raise.fsti(31,4-31,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable_inst @u0 @u1)
     (Pulse.Lib.Raise.raisable @u0 (U_max @u0 @u1)))
    :pattern ((Pulse.Lib.Raise.raisable_inst @u0 @u1))
    :qid typing_Pulse.Lib.Raise.raisable_inst))
  :named typing_Pulse.Lib.Raise.raisable_inst))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raise_t; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(35,4-35,11); use=Pulse.Lib.Raise.fsti(35,4-35,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Pulse.Lib.Raise.raisable @u0 @u1)) (HasType @x3 (Tm_type @u0)))
     (HasType (Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3) (Tm_type @u1)))
    :pattern ((Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3))
    :qid typing_Pulse.Lib.Raise.raise_t))
  :named typing_Pulse.Lib.Raise.raise_t))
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
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,4-20,9); use=PulseCore.HoareStateMonad.fsti(20,4-20,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid typing_PulseCore.HoareStateMonad.ens_t))
  :named typing_PulseCore.HoareStateMonad.ens_t))
; free var typing
;;; Fact-ids: Name PulseCore.HoareStateMonad.req_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(19,4-19,9); use=PulseCore.HoareStateMonad.fsti(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.HoareStateMonad.req_t @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.HoareStateMonad.req_t @u0 @x1))
    :qid typing_PulseCore.HoareStateMonad.req_t))
  :named typing_PulseCore.HoareStateMonad.req_t))
; free var typing
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(22,4-22,6); use=PulseCore.HoareStateMonad.fsti(22,4-22,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.HoareStateMonad.req_t @u0 @x2))
      (HasType @x5 (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3)))
     (HasType (PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.HoareStateMonad.st))
  :named typing_PulseCore.HoareStateMonad.st))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(96,4-96,15); use=PulseCore.IndirectionTheorySep.fsti(96,4-96,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
     (HasType (PulseCore.IndirectionTheorySep.affine_prop @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.affine_prop @x0))
    :qid typing_PulseCore.IndirectionTheorySep.affine_prop))
  :named typing_PulseCore.IndirectionTheorySep.affine_prop))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.budget; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(31,4-31,10); use=PulseCore.IndirectionTheorySep.fsti(31,4-31,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType (PulseCore.IndirectionTheorySep.budget @x0) Prims.int))
    :pattern ((PulseCore.IndirectionTheorySep.budget @x0))
    :qid typing_PulseCore.IndirectionTheorySep.budget))
  :named typing_PulseCore.IndirectionTheorySep.budget))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.credits; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(29,4-29,11); use=PulseCore.IndirectionTheorySep.fsti(29,4-29,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType (PulseCore.IndirectionTheorySep.credits @x0) Prims.nat))
    :pattern ((PulseCore.IndirectionTheorySep.credits @x0))
    :qid typing_PulseCore.IndirectionTheorySep.credits))
  :named typing_PulseCore.IndirectionTheorySep.credits))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.current_loc; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(30,4-30,15); use=PulseCore.IndirectionTheorySep.fsti(30,4-30,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType (PulseCore.IndirectionTheorySep.current_loc @x0) Pulse.Lib.Loc.loc_id))
    :pattern ((PulseCore.IndirectionTheorySep.current_loc @x0))
    :qid typing_PulseCore.IndirectionTheorySep.current_loc))
  :named typing_PulseCore.IndirectionTheorySep.current_loc))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,4-75,12); use=PulseCore.IndirectionTheorySep.fsti(75,4-75,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.mem)
      (HasType @x1 PulseCore.IndirectionTheorySep.mem))
     (HasType
      (PulseCore.IndirectionTheorySep.disjoint @x0 @x1)
      (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1)))
    :pattern ((PulseCore.IndirectionTheorySep.disjoint @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.disjoint))
  :named typing_PulseCore.IndirectionTheorySep.disjoint))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.emp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(58,4-58,7); use=PulseCore.IndirectionTheorySep.fsti(58,4-58,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.IndirectionTheorySep.emp @u0) PulseCore.IndirectionTheorySep.slprop)
    :pattern ((PulseCore.IndirectionTheorySep.emp @u0))
    :qid typing_PulseCore.IndirectionTheorySep.emp))
  :named typing_PulseCore.IndirectionTheorySep.emp))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.full_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.full_mem
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.full_mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_invariant; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(289,4-289,18); use=PulseCore.IndirectionTheorySep.fsti(289,4-289,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.inames)
      (HasType @x1 PulseCore.IndirectionTheorySep.mem))
     (HasType
      (PulseCore.IndirectionTheorySep.hogs_invariant @x0 @x1)
      PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_invariant @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.hogs_invariant))
  :named typing_PulseCore.IndirectionTheorySep.hogs_invariant))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.implies; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(196,4-196,11); use=PulseCore.IndirectionTheorySep.fsti(196,4-196,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.IndirectionTheorySep.implies @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.implies @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.implies))
  :named typing_PulseCore.IndirectionTheorySep.implies))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inames; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.inames (Tm_type U_zero))
  :named typing_PulseCore.IndirectionTheorySep.inames))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,4-99,10); use=PulseCore.IndirectionTheorySep.fsti(99,4-99,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
     (HasType (PulseCore.IndirectionTheorySep.interp @x0) Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
    :pattern ((PulseCore.IndirectionTheorySep.interp @x0))
    :qid typing_PulseCore.IndirectionTheorySep.interp))
  :named typing_PulseCore.IndirectionTheorySep.interp))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.iref; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.iref (Tm_type U_zero))
  :named typing_PulseCore.IndirectionTheorySep.iref))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.is_full; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(53,4-53,11); use=PulseCore.IndirectionTheorySep.fsti(53,4-53,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType (PulseCore.IndirectionTheorySep.is_full @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.is_full @x0))
    :qid typing_PulseCore.IndirectionTheorySep.is_full))
  :named typing_PulseCore.IndirectionTheorySep.is_full))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,4-79,8); use=PulseCore.IndirectionTheorySep.fsti(79,4-79,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.mem)
      (HasType @x1 (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)))
     (HasType
      (PulseCore.IndirectionTheorySep.join @x0 @x1)
      (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1)))
    :pattern ((PulseCore.IndirectionTheorySep.join @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.join))
  :named typing_PulseCore.IndirectionTheorySep.join))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(190,4-190,9); use=PulseCore.IndirectionTheorySep.fsti(190,4-190,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
     (HasType (PulseCore.IndirectionTheorySep.later @x0) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.later @x0))
    :qid typing_PulseCore.IndirectionTheorySep.later))
  :named typing_PulseCore.IndirectionTheorySep.later))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.level; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(28,4-28,9); use=PulseCore.IndirectionTheorySep.fsti(28,4-28,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType (PulseCore.IndirectionTheorySep.level @x0) Prims.nat))
    :pattern ((PulseCore.IndirectionTheorySep.level @x0))
    :qid typing_PulseCore.IndirectionTheorySep.level))
  :named typing_PulseCore.IndirectionTheorySep.level))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(241,4-241,7); use=PulseCore.IndirectionTheorySep.fsti(241,4-241,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     (HasType (PulseCore.IndirectionTheorySep.loc @x0) Tm_refine_4871a9f243c2b399e673c52f0c177140))
    :pattern ((PulseCore.IndirectionTheorySep.loc @x0))
    :qid typing_PulseCore.IndirectionTheorySep.loc))
  :named typing_PulseCore.IndirectionTheorySep.loc))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.mem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem_invariant; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(291,4-291,17); use=PulseCore.IndirectionTheorySep.fsti(291,4-291,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.inames)
      (HasType @x1 PulseCore.IndirectionTheorySep.mem))
     (HasType
      (PulseCore.IndirectionTheorySep.mem_invariant @x0 @x1)
      PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.mem_invariant @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.mem_invariant))
  :named typing_PulseCore.IndirectionTheorySep.mem_invariant))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.on; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(246,4-246,6); use=PulseCore.IndirectionTheorySep.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.IndirectionTheorySep.on @x0 @x1) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.on @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.on))
  :named typing_PulseCore.IndirectionTheorySep.on))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,4-60,8); use=PulseCore.IndirectionTheorySep.fsti(60,4-60,8)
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(203,4-203,12); use=PulseCore.IndirectionTheorySep.fsti(203,4-203,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
     (HasType (PulseCore.IndirectionTheorySep.timeless @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.timeless @x0))
    :qid typing_PulseCore.IndirectionTheorySep.timeless))
  :named typing_PulseCore.IndirectionTheorySep.timeless))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.timeless_mem
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.timeless_mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless_mem_of; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(27,4-27,19); use=PulseCore.IndirectionTheorySep.fsti(27,4-27,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType
      (PulseCore.IndirectionTheorySep.timeless_mem_of @x0)
      PulseCore.IndirectionTheorySep.timeless_mem))
    :pattern ((PulseCore.IndirectionTheorySep.timeless_mem_of @x0))
    :qid typing_PulseCore.IndirectionTheorySep.timeless_mem_of))
  :named typing_PulseCore.IndirectionTheorySep.timeless_mem_of))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics._eq; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType PulseCore.InstantiatedSemantics._eq Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664)
  :named typing_PulseCore.InstantiatedSemantics._eq))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.emp; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(47,4-47,7); use=PulseCore.InstantiatedSemantics.fst(47,4-47,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.InstantiatedSemantics.emp @u0) PulseCore.IndirectionTheorySep.slprop)
    :pattern ((PulseCore.InstantiatedSemantics.emp @u0))
    :qid typing_PulseCore.InstantiatedSemantics.emp))
  :named typing_PulseCore.InstantiatedSemantics.emp))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.laws; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(24,4-24,8); use=PulseCore.InstantiatedSemantics.fst(24,4-24,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.unit)
     (HasType (PulseCore.InstantiatedSemantics.laws @x0) Tm_refine_76f79c571fd1c6934619552678badbcf))
    :pattern ((PulseCore.InstantiatedSemantics.laws @x0))
    :qid typing_PulseCore.InstantiatedSemantics.laws))
  :named typing_PulseCore.InstantiatedSemantics.laws))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.lower; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(84,4-84,9); use=PulseCore.InstantiatedSemantics.fst(84,4-84,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.InstantiatedSemantics.lower @u0 @x1) (Tm_type U_zero)))
    :pattern ((PulseCore.InstantiatedSemantics.lower @u0 @x1))
    :qid typing_PulseCore.InstantiatedSemantics.lower))
  :named typing_PulseCore.InstantiatedSemantics.lower))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.op_Star_Star; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(50,4-50,16); use=PulseCore.InstantiatedSemantics.fst(50,4-50,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType
      (PulseCore.InstantiatedSemantics.op_Star_Star @x0 @x1)
      PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.op_Star_Star @x0 @x1))
    :qid typing_PulseCore.InstantiatedSemantics.op_Star_Star))
  :named typing_PulseCore.InstantiatedSemantics.op_Star_Star))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   PulseCore.InstantiatedSemantics.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.InstantiatedSemantics.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.state; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(43,4-43,9); use=PulseCore.InstantiatedSemantics.fst(43,4-43,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (PulseCore.InstantiatedSemantics.state @u0)
     (PulseCore.Semantics.state (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern ((PulseCore.InstantiatedSemantics.state @u0))
    :qid typing_PulseCore.InstantiatedSemantics.state))
  :named typing_PulseCore.InstantiatedSemantics.state))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.state0; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(32,4-32,10); use=PulseCore.InstantiatedSemantics.fst(32,4-32,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.inames)
     (HasType
      (PulseCore.InstantiatedSemantics.state0 @x0)
      (PulseCore.Semantics.state (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern ((PulseCore.InstantiatedSemantics.state0 @x0))
    :qid typing_PulseCore.InstantiatedSemantics.state0))
  :named typing_PulseCore.InstantiatedSemantics.state0))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.stt; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(85,4-85,7); use=PulseCore.InstantiatedSemantics.fst(85,4-85,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x3 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u0)))
     (HasType (PulseCore.InstantiatedSemantics.stt @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((PulseCore.InstantiatedSemantics.stt @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.InstantiatedSemantics.stt))
  :named typing_PulseCore.InstantiatedSemantics.stt))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem_pred; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(111,4-111,17); use=PulseCore.MemoryAlt.fsti(111,4-111,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.MemoryAlt.mem @u0))
     (HasType (PulseCore.MemoryAlt.full_mem_pred @u0 @x1) Prims.prop))
    :pattern ((PulseCore.MemoryAlt.full_mem_pred @u0 @x1))
    :qid typing_PulseCore.MemoryAlt.full_mem_pred))
  :named typing_PulseCore.MemoryAlt.full_mem_pred))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid typing_PulseCore.MemoryAlt.mem))
  :named typing_PulseCore.MemoryAlt.mem))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkaction__item__pre; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(102,2-102,5); use=PulseCore.Semantics.fst(102,2-102,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (PulseCore.Semantics.state @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.Semantics.action @u0 @u1 @x2 @x3)))
     (HasType
      (PulseCore.Semantics.__proj__Mkaction__item__pre @u0 @u1 @x2 @x3 @x4)
      (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x2)))
    :pattern ((PulseCore.Semantics.__proj__Mkaction__item__pre @u0 @u1 @x2 @x3 @x4))
    :qid typing_PulseCore.Semantics.__proj__Mkaction__item__pre))
  :named typing_PulseCore.Semantics.__proj__Mkaction__item__pre))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(57,2-57,8); use=PulseCore.Semantics.fst(57,2-57,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Semantics.state @u0))
     (HasType
      (PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1)
      (Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 @u0 @x1)))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__budget @u0 @x1))
    :qid typing_PulseCore.Semantics.__proj__Mkstate__item__budget))
  :named typing_PulseCore.Semantics.__proj__Mkstate__item__budget))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__emp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(59,2-59,5); use=PulseCore.Semantics.fst(59,2-59,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Semantics.state @u0))
     (HasType
      (PulseCore.Semantics.__proj__Mkstate__item__emp @u0 @x1)
      (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x1)))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__emp @u0 @x1))
    :qid typing_PulseCore.Semantics.__proj__Mkstate__item__emp))
  :named typing_PulseCore.Semantics.__proj__Mkstate__item__emp))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__interp; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(61,2-61,8); use=PulseCore.Semantics.fst(61,2-61,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Semantics.state @u0))
     (HasType
      (PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1)
      (Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a @u0 @x1)))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__interp @u0 @x1))
    :qid typing_PulseCore.Semantics.__proj__Mkstate__item__interp))
  :named typing_PulseCore.Semantics.__proj__Mkstate__item__interp))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__invariant; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(62,2-62,11); use=PulseCore.Semantics.fst(62,2-62,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Semantics.state @u0))
     (HasType
      (PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1)
      (Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 @u0 @x1)))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__invariant @u0 @x1))
    :qid typing_PulseCore.Semantics.__proj__Mkstate__item__invariant))
  :named typing_PulseCore.Semantics.__proj__Mkstate__item__invariant))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__pred; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(58,2-58,6); use=PulseCore.Semantics.fst(58,2-58,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Semantics.state @u0))
     (HasType (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x1))
    :qid typing_PulseCore.Semantics.__proj__Mkstate__item__pred))
  :named typing_PulseCore.Semantics.__proj__Mkstate__item__pred))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__s; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-56,3); use=PulseCore.Semantics.fst(56,2-56,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Semantics.state @u0))
     (HasType (PulseCore.Semantics.__proj__Mkstate__item__s @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__s @u0 @x1))
    :qid typing_PulseCore.Semantics.__proj__Mkstate__item__s))
  :named typing_PulseCore.Semantics.__proj__Mkstate__item__s))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(60,2-60,6); use=PulseCore.Semantics.fst(60,2-60,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Semantics.state @u0))
     (HasType
      (PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1)
      (Tm_arrow_f07461e28a890c2e4de09153f332cd5b @u0 @x1)))
    :pattern ((PulseCore.Semantics.__proj__Mkstate__item__star @u0 @x1))
    :qid typing_PulseCore.Semantics.__proj__Mkstate__item__star))
  :named typing_PulseCore.Semantics.__proj__Mkstate__item__star))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.as_post; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(111,4-111,11); use=PulseCore.Semantics.fst(111,4-111,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (PulseCore.Semantics.state @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x2)))
     (HasType
      (PulseCore.Semantics.as_post @u0 @u1 @x2 @x3 @x4)
      (PulseCore.Semantics.post @u0 @u1 @x2 @x3)))
    :pattern ((PulseCore.Semantics.as_post @u0 @u1 @x2 @x3 @x4))
    :qid typing_PulseCore.Semantics.as_post))
  :named typing_PulseCore.Semantics.as_post))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,4-33,15); use=PulseCore.Semantics.fst(33,4-33,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (PulseCore.Semantics.associative @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Semantics.associative @u0 @x1 @x2))
    :qid typing_PulseCore.Semantics.associative))
  :named typing_PulseCore.Semantics.associative))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(36,4-36,15); use=PulseCore.Semantics.fst(36,4-36,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (PulseCore.Semantics.commutative @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Semantics.commutative @u0 @x1 @x2))
    :qid typing_PulseCore.Semantics.commutative))
  :named typing_PulseCore.Semantics.commutative))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(39,4-39,11); use=PulseCore.Semantics.fst(39,4-39,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Semantics.is_unit))
  :named typing_PulseCore.Semantics.is_unit))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.post; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(67,4-67,8); use=PulseCore.Semantics.fst(67,4-67,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (PulseCore.Semantics.state @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (PulseCore.Semantics.post @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.Semantics.post @u0 @u1 @x2 @x3))
    :qid typing_PulseCore.Semantics.post))
  :named typing_PulseCore.Semantics.post))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.st_sep; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(83,4-83,10); use=PulseCore.Semantics.fst(83,4-83,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (PulseCore.Semantics.state @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x2))
      (HasType @x5 (Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 @x3 @u0 @x2 @u1)))
     (HasType (PulseCore.Semantics.st_sep @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.Semantics.st_sep @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Semantics.st_sep))
  :named typing_PulseCore.Semantics.st_sep))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(74,4-74,14); use=PulseCore.Semantics.fst(74,4-74,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (PulseCore.Semantics.state @u0))
      (HasType @x3 (Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x2))
      (HasType @x6 (Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 @x4 @u0 @x2 @u1)))
     (HasType (PulseCore.Semantics.st_sep_aux @u0 @u1 @x2 @x3 @x4 @x5 @x6) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.Semantics.st_sep_aux @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_PulseCore.Semantics.st_sep_aux))
  :named typing_PulseCore.Semantics.st_sep_aux))
; typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,11-37,28); use=PulseCore.Semantics.fst(37,11-37,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
  :named typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
; typing_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,11-34,42); use=PulseCore.Semantics.fst(34,11-34,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x0 @u1 @x2))
    :qid typing_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51))
  :named typing_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51))
; typing_Tm_abs_3aa8170202737e077365ca2786b84e2b
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,13-34,42); use=PulseCore.Semantics.fst(34,13-34,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_3aa8170202737e077365ca2786b84e2b @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_3aa8170202737e077365ca2786b84e2b @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_3aa8170202737e077365ca2786b84e2b))
  :named typing_Tm_abs_3aa8170202737e077365ca2786b84e2b))
; typing_Tm_abs_403f7ffa43db7afe882f75e016abc4cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,9-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,9-97,63)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0)
     Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
    :pattern ((Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0))
    :qid typing_Tm_abs_403f7ffa43db7afe882f75e016abc4cd))
  :named typing_Tm_abs_403f7ffa43db7afe882f75e016abc4cd))
; typing_Tm_abs_439291eb40d9ce9b18b4447b3a42943d
;;; Fact-ids: Name PulseCore.Semantics.action; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkaction; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(107,26-107,48); use=PulseCore.Semantics.fst(107,26-107,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_439291eb40d9ce9b18b4447b3a42943d @x0 @u1 @x2 @u3 @x4 @x5)
     (Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_439291eb40d9ce9b18b4447b3a42943d @x0 @u1 @x2 @u3 @x4 @x5))
    :qid typing_Tm_abs_439291eb40d9ce9b18b4447b3a42943d))
  :named typing_Tm_abs_439291eb40d9ce9b18b4447b3a42943d))
; typing_Tm_abs_51d6c4fee5631aa69706cd69108fea55
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,13-34,42); use=PulseCore.Semantics.fst(34,13-34,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_51d6c4fee5631aa69706cd69108fea55))
  :named typing_Tm_abs_51d6c4fee5631aa69706cd69108fea55))
; typing_Tm_abs_5d661bc29de5f662578799836804c095
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.stt; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.Semantics.fst(67,29-67,35); use=PulseCore.Semantics.fst(67,25-67,28)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_5d661bc29de5f662578799836804c095 @x0 @u1)
     (Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 @x0 @u1))
    :pattern ((Tm_abs_5d661bc29de5f662578799836804c095 @x0 @u1))
    :qid typing_Tm_abs_5d661bc29de5f662578799836804c095))
  :named typing_Tm_abs_5d661bc29de5f662578799836804c095))
; typing_Tm_abs_6f638d66e8e936f7df8061da26416397
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,11-37,28); use=PulseCore.Semantics.fst(37,11-37,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_6f638d66e8e936f7df8061da26416397 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6f638d66e8e936f7df8061da26416397 @x0 @u1 @x2))
    :qid typing_Tm_abs_6f638d66e8e936f7df8061da26416397))
  :named typing_Tm_abs_6f638d66e8e936f7df8061da26416397))
; typing_Tm_abs_707120434cfb363106752296fc3ff3b9
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_707120434cfb363106752296fc3ff3b9 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_707120434cfb363106752296fc3ff3b9 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_707120434cfb363106752296fc3ff3b9))
  :named typing_Tm_abs_707120434cfb363106752296fc3ff3b9))
; typing_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,9-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,9-97,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x0 @x1)
     Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
    :pattern ((Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x0 @x1))
    :qid typing_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c))
  :named typing_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c))
; typing_Tm_abs_98d2b5c72d6e9d2a217f21298096b281
;;; Fact-ids: Name PulseCore.Semantics.post; Namespace PulseCore.Semantics
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.Semantics.fst(67,25-67,28)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_98d2b5c72d6e9d2a217f21298096b281 @x0 @u1 @u2 @x3)
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2))
    :pattern ((Tm_abs_98d2b5c72d6e9d2a217f21298096b281 @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_98d2b5c72d6e9d2a217f21298096b281))
  :named typing_Tm_abs_98d2b5c72d6e9d2a217f21298096b281))
; typing_Tm_abs_9d6e553e83c4aa6e53b943eb9151e741
;;; Fact-ids: Name PulseCore.Semantics.as_post; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(111,43-111,44); use=PulseCore.Semantics.fst(113,23-113,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_9d6e553e83c4aa6e53b943eb9151e741 @x0 @u1 @x2 @u3 @x4)
     (Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_9d6e553e83c4aa6e53b943eb9151e741 @x0 @u1 @x2 @u3 @x4))
    :qid typing_Tm_abs_9d6e553e83c4aa6e53b943eb9151e741))
  :named typing_Tm_abs_9d6e553e83c4aa6e53b943eb9151e741))
; typing_Tm_abs_a203691f351850021469775afca4b410
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(80,15-80,70); use=PulseCore.Semantics.fst(80,15-80,70)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a203691f351850021469775afca4b410 @u0 @x1 @x2 @x3)
     (Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe @u0 @x1))
    :pattern ((Tm_abs_a203691f351850021469775afca4b410 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_a203691f351850021469775afca4b410))
  :named typing_Tm_abs_a203691f351850021469775afca4b410))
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
; typing_Tm_abs_e97c535ebdea66bb674cbae04d3b7e10
;;; Fact-ids: Name PulseCore.Semantics.st_sep_aux; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(81,20-81,94); use=PulseCore.Semantics.fst(81,20-81,94)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_e97c535ebdea66bb674cbae04d3b7e10 @u0 @x1 @x2 @u3 @x4 @x5)
     (Tm_arrow_21908728c1fd98e833474c735f756707 @u0 @x1 @x2 @u3))
    :pattern ((Tm_abs_e97c535ebdea66bb674cbae04d3b7e10 @u0 @x1 @x2 @u3 @x4 @x5))
    :qid typing_Tm_abs_e97c535ebdea66bb674cbae04d3b7e10))
  :named typing_Tm_abs_e97c535ebdea66bb674cbae04d3b7e10))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(128,4-128,7); use=PulseCore.Semantics.fst(128,4-128,7)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (PulseCore.Semantics.Ret@tok @u0 @u1 @u2)
     (Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845 @u0 @u1 @u2))
    :pattern ((PulseCore.Semantics.Ret@tok @u0 @u1 @u2))
    :qid typing_tok_PulseCore.Semantics.Ret@tok))
  :named typing_tok_PulseCore.Semantics.Ret@tok))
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
(declare-fun Tm_refine_d6df174ae7e1136597753aa5dae173fe (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,50); use=Pulse.Lib.Core.fst(281,4-281,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d6df174ae7e1136597753aa5dae173fe))
  :named refinement_kinding_Tm_refine_d6df174ae7e1136597753aa5dae173fe))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,50); use=Pulse.Lib.Core.fst(281,4-281,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Core.fsti(660,19-660,48); use=Pulse.Lib.Core.fst(281,4-281,13)
      (= (Pulse.Lib.Loc.process_of @x1) (Pulse.Lib.Loc.process_of @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x2)))
    :qid refinement_interpretation_Tm_refine_d6df174ae7e1136597753aa5dae173fe))
  :named refinement_interpretation_Tm_refine_d6df174ae7e1136597753aa5dae173fe))
; haseq for Tm_refine_d6df174ae7e1136597753aa5dae173fe
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,50); use=Pulse.Lib.Core.fst(281,4-281,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x0))))
    :qid haseqTm_refine_d6df174ae7e1136597753aa5dae173fe))
  :named haseqTm_refine_d6df174ae7e1136597753aa5dae173fe))

(declare-fun Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d () Term)
; typing_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
  :named typing_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d))
; interpretation_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,98-660,101); use=Pulse.Lib.Core.fst(281,4-281,13)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d @x0) (Pulse.Lib.Core.emp Dummy_value))
    :pattern ((ApplyTT Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d @x0))
    :qid interpretation_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d))
  :named interpretation_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d))
; l': loc_id{process_of l' == process_of l}   -> divergent fn        requires loc l' ** on l pre        ensures emp
(declare-fun Tm_arrow_2928d60b3a6bc82296f845847272b438 (Term Term) Term)
; kinding_Tm_arrow_2928d60b3a6bc82296f845847272b438
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,102); use=Pulse.Lib.Core.fst(281,4-281,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_2928d60b3a6bc82296f845847272b438 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_2928d60b3a6bc82296f845847272b438 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_2928d60b3a6bc82296f845847272b438))
  :named kinding_Tm_arrow_2928d60b3a6bc82296f845847272b438))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,102); use=Pulse.Lib.Core.fst(281,4-281,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2928d60b3a6bc82296f845847272b438 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2928d60b3a6bc82296f845847272b438 @x2 @x3)))
    :qid Pulse.Lib.Core_pre_typing_Tm_arrow_2928d60b3a6bc82296f845847272b438))
  :named Pulse.Lib.Core_pre_typing_Tm_arrow_2928d60b3a6bc82296f845847272b438))
; interpretation_Tm_arrow_2928d60b3a6bc82296f845847272b438
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,102); use=Pulse.Lib.Core.fst(281,4-281,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2928d60b3a6bc82296f845847272b438 @x1 @x2))
     (and
      ;; def=Pulse.Lib.Core.fsti(660,7-660,102); use=Pulse.Lib.Core.fst(281,4-281,13)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x1))
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (Pulse.Lib.Core.on @x1 @x2))
           Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_2928d60b3a6bc82296f845847272b438.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2928d60b3a6bc82296f845847272b438 @x1 @x2)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_2928d60b3a6bc82296f845847272b438))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_2928d60b3a6bc82296f845847272b438))
; Encoding query formula : forall (pre: Pulse.Lib.Core.slprop)
;   (l: Pulse.Lib.Loc.loc_id)
;   (f:
;   (l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l' == Pulse.Lib.Loc.process_of l}
;       -> divergent fn
;            requires Pulse.Lib.Core.loc l' ** Pulse.Lib.Core.on l pre
;            ensures Pulse.Lib.Core.emp)).
;   (* - Could not prove post-condition *)
;   forall (b: Pulse.Lib.Loc.loc_id).
;     l == b ==> Pulse.Lib.Loc.process_of b == Pulse.Lib.Loc.process_of l
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fork_core’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_arrow_2928d60b3a6bc82296f845847272b438 @x1 @x0)))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(281,24-283,35)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Pulse.Lib.Loc.loc_id)
          ;; def=Pulse.Lib.Core.fst(281,19-282,8); use=Pulse.Lib.Core.fst(282,6-282,12)
          (= @x1 @x3))
         ;; def=Pulse.Lib.Core.fsti(660,19-660,48); use=Pulse.Lib.Core.fst(283,32-283,34)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fsti(660,19-660,48); use=Pulse.Lib.Core.fst(283,32-283,34)
          (= (Pulse.Lib.Loc.process_of @x3) (Pulse.Lib.Loc.process_of @x1))))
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

; QUERY ID: (Pulse.Lib.Core.fork_core, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.slprop_equiv (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop_equiv (Term Term) Term)
; Equation for Pulse.Lib.Core.slprop_equiv
;;; Fact-ids: Name Pulse.Lib.Core.slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(61,4-61,16); use=Pulse.Lib.Core.fst(61,4-61,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.slprop_equiv @x0 @x1)
     (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
    :pattern ((Pulse.Lib.Core.slprop_equiv @x0 @x1))
    :qid equation_Pulse.Lib.Core.slprop_equiv))
  :named equation_Pulse.Lib.Core.slprop_equiv))
; Equation for PulseCore.InstantiatedSemantics.slprop_equiv
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(61,4-61,16); use=PulseCore.InstantiatedSemantics.fst(61,4-61,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1)
     (Prims.eq2
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.IndirectionTheorySep.slprop
      @x0
      @x1))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
    :qid equation_PulseCore.InstantiatedSemantics.slprop_equiv))
  :named equation_PulseCore.InstantiatedSemantics.slprop_equiv))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(61,4-61,16); use=Pulse.Lib.Core.fst(61,4-61,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.slprop_equiv @x0 @x1) Prims.prop))
    :pattern ((Pulse.Lib.Core.slprop_equiv @x0 @x1))
    :qid typing_Pulse.Lib.Core.slprop_equiv))
  :named typing_Pulse.Lib.Core.slprop_equiv))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(61,4-61,16); use=PulseCore.InstantiatedSemantics.fst(61,4-61,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1) Prims.prop))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
    :qid typing_PulseCore.InstantiatedSemantics.slprop_equiv))
  :named typing_PulseCore.InstantiatedSemantics.slprop_equiv))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (pf: Prims.squash (Pulse.Lib.Core.slprop_equiv p q)).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (PulseCore.InstantiatedSemantics.slprop_equiv p q <==> p == q) ==> q == p
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rewrite’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x0 @x1))))
      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(287,4-287,21)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.unit)
          ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(287,4-287,21)
          (iff
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(287,4-287,21)
           (Valid
            ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(287,4-287,21)
            (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(287,4-287,21)
           (= @x0 @x1)))
         ;; def=Pulse.Lib.Core.fst(285,12-285,15); use=Pulse.Lib.Core.fst(288,4-288,12)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fst(285,12-285,15); use=Pulse.Lib.Core.fst(288,4-288,12)
          (= @x1 @x0)))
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

; QUERY ID: (Pulse.Lib.Core.rewrite, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.return_slprop_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(63,47-63,55); use=PulseCore.InstantiatedSemantics.fst(63,47-63,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.return_slprop_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(63,47-63,55); use=PulseCore.InstantiatedSemantics.fst(63,47-63,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.InstantiatedSemantics.fst(63,47-63,55); use=PulseCore.InstantiatedSemantics.fst(63,47-63,55)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement kinding
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.return_slprop_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(63,47-63,55); use=PulseCore.InstantiatedSemantics.fst(63,47-63,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (_: Prims.squash (p1 == p2)).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash (Pulse.Lib.Core.slprop_equiv p1 p1)).
;     Pulse.Lib.Core.slprop_equiv p1 p1 ==> Pulse.Lib.Core.slprop_equiv p1 p2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_equiv_ext'’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fsti(692,25-692,45)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x0 @x0)))
          ;; def=Pulse.Lib.Core.fsti(119,36-119,54); use=Pulse.Lib.Core.fsti(692,25-692,42)
          (Valid
           ;; def=Pulse.Lib.Core.fsti(119,36-119,54); use=Pulse.Lib.Core.fsti(692,25-692,42)
           (Pulse.Lib.Core.slprop_equiv @x0 @x0)))
         ;; def=Pulse.Lib.Core.fsti(692,4-692,22); use=Pulse.Lib.Core.fsti(692,25-692,45)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fsti(692,4-692,22); use=Pulse.Lib.Core.fsti(692,25-692,45)
          (Valid
           ;; def=Pulse.Lib.Core.fsti(692,4-692,22); use=Pulse.Lib.Core.fsti(692,25-692,45)
           (Pulse.Lib.Core.slprop_equiv @x0 @x1))))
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

; QUERY ID: (Pulse.Lib.Core.slprop_equiv_ext', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b () Term)
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.with_tactic; Namespace FStar.Tactics.Effect
(assert
 (! (HasType Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_5249f7352eb7f6f04c21c7306d67299c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(293,15-293,62); use=Pulse.Lib.Core.fst(293,15-293,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5249f7352eb7f6f04c21c7306d67299c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5249f7352eb7f6f04c21c7306d67299c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5249f7352eb7f6f04c21c7306d67299c))
  :named refinement_kinding_Tm_refine_5249f7352eb7f6f04c21c7306d67299c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(293,15-293,62); use=Pulse.Lib.Core.fst(293,15-293,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5249f7352eb7f6f04c21c7306d67299c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fst(293,41-293,59); use=Pulse.Lib.Core.fst(293,41-293,59)
      (Valid
       ;; def=Pulse.Lib.Core.fst(293,41-293,59); use=Pulse.Lib.Core.fst(293,41-293,59)
       (Pulse.Lib.Core.slprop_equiv @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5249f7352eb7f6f04c21c7306d67299c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5249f7352eb7f6f04c21c7306d67299c))
  :named refinement_interpretation_Tm_refine_5249f7352eb7f6f04c21c7306d67299c))
; haseq for Tm_refine_5249f7352eb7f6f04c21c7306d67299c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(293,15-293,62); use=Pulse.Lib.Core.fst(293,15-293,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5249f7352eb7f6f04c21c7306d67299c @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5249f7352eb7f6f04c21c7306d67299c @x0 @x1))))
    :qid haseqTm_refine_5249f7352eb7f6f04c21c7306d67299c))
  :named haseqTm_refine_5249f7352eb7f6f04c21c7306d67299c))
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (t: (_: Prims.unit -> FStar.Tactics.Effect.Tac Prims.unit))
;   (_:
;   _: Prims.unit{FStar.Tactics.Effect.with_tactic t (Pulse.Lib.Core.slprop_equiv p q) <: Prims.prop})
; .
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (FStar.Tactics.Effect.with_tactic t (Pulse.Lib.Core.slprop_equiv p q) ==>
;       Pulse.Lib.Core.slprop_equiv p q) ==>
;     Pulse.Lib.Core.slprop_equiv p q
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rewrite_by’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b)
       (HasType @x3 (Tm_refine_5249f7352eb7f6f04c21c7306d67299c @x0 @x1)))
      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(295,43-295,58)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 Prims.unit)
          ;; def=FStar.Tactics.Effect.fsti(171,10-171,39); use=Pulse.Lib.Core.fst(295,43-295,58)
          (implies
           ;; def=Pulse.Lib.Core.fst(295,61-295,79); use=Pulse.Lib.Core.fst(295,43-295,58)
           (Valid
            ;; def=Pulse.Lib.Core.fst(295,61-295,79); use=Pulse.Lib.Core.fst(295,43-295,58)
            (Pulse.Lib.Core.slprop_equiv @x0 @x1))
           ;; def=Pulse.Lib.Core.fst(295,61-295,79); use=Pulse.Lib.Core.fst(295,43-295,58)
           (Valid
            ;; def=Pulse.Lib.Core.fst(295,61-295,79); use=Pulse.Lib.Core.fst(295,43-295,58)
            (Pulse.Lib.Core.slprop_equiv @x0 @x1))))
         ;; def=Pulse.Lib.Core.fst(295,20-295,38); use=Pulse.Lib.Core.fst(295,41-295,79)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fst(295,20-295,38); use=Pulse.Lib.Core.fst(295,41-295,79)
          (Valid
           ;; def=Pulse.Lib.Core.fst(295,20-295,38); use=Pulse.Lib.Core.fst(295,41-295,79)
           (Pulse.Lib.Core.slprop_equiv @x0 @x1))))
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

; QUERY ID: (Pulse.Lib.Core.rewrite_by, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.prop) (_: Prims.squash p). (* - Could not prove post-condition *) p
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intro_pure’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 (Prims.squash @x0)))
      ;; def=Pulse.Lib.Core.fst(301,15-301,16); use=Pulse.Lib.Core.fst(301,36-301,38)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fst(301,15-301,16); use=Pulse.Lib.Core.fst(301,34-301,35)
       (Valid
        ;; def=Pulse.Lib.Core.fst(301,15-301,16); use=Pulse.Lib.Core.fst(301,34-301,35)
        @x0)))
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

; QUERY ID: (Pulse.Lib.Core.intro_pure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_f1ecc6ab6882a651504f328937700647 () Term)
; haseq for Tm_refine_f1ecc6ab6882a651504f328937700647
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1ecc6ab6882a651504f328937700647))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f1ecc6ab6882a651504f328937700647))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (_: Prims.squash Prims.l_False). (* - Could not prove post-condition *) Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let unreachable’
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
    (! (implies (HasType @x0 Tm_refine_f1ecc6ab6882a651504f328937700647) label_1) :qid @query)))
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

; QUERY ID: (Pulse.Lib.Core.unreachable, 1)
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
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun PulseCore.Action.iref () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Equation for Pulse.Lib.Core.iname
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.iname PulseCore.Action.iref) :named equation_Pulse.Lib.Core.iname))
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; Equation for PulseCore.Action.iref
;;; Fact-ids: Name PulseCore.Action.iref; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.iref PulseCore.IndirectionTheorySep.iref)
  :named equation_PulseCore.Action.iref))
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
;;; Fact-ids: Name PulseCore.Action.iref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.iref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Action.iref))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
; free var typing
;;; Fact-ids: Name PulseCore.Action.iref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.iref (Tm_type U_zero)) :named typing_PulseCore.Action.iref))
(push) ;; push{1
; xs : Prims.list Pulse.Lib.Core.iname (Prims.list Pulse.Lib.Core.iname)
(declare-fun x_5d68ec1f1ec1847a625ac632c66a517d_0 () Term)
; binder_x_5d68ec1f1ec1847a625ac632c66a517d_0
;;; Fact-ids: 
(assert
 (! (HasType x_5d68ec1f1ec1847a625ac632c66a517d_0 (Prims.list U_zero Pulse.Lib.Core.iname))
  :named binder_x_5d68ec1f1ec1847a625ac632c66a517d_0))
(declare-fun Tm_refine_651d126562189c73275b3449f62bea25 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_651d126562189c73275b3449f62bea25 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_651d126562189c73275b3449f62bea25))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(819,20-822,38); use=Pulse.Lib.Core.fsti(819,20-822,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_651d126562189c73275b3449f62bea25)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Pulse.Lib.Core.iname))
      ;; def=Pulse.Lib.Core.fsti(820,2-822,38); use=Pulse.Lib.Core.fsti(820,2-822,38)
      ;; def=Pulse.Lib.Core.fsti(820,2-822,38); use=Pulse.Lib.Core.fsti(820,2-822,38)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(820,2-822,38); use=Pulse.Lib.Core.fsti(820,2-822,38)
       (Prims.precedes
        U_zero
        U_zero
        (Prims.list U_zero Pulse.Lib.Core.iname)
        (Prims.list U_zero Pulse.Lib.Core.iname)
        @x1
        x_5d68ec1f1ec1847a625ac632c66a517d_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_651d126562189c73275b3449f62bea25))
    :qid refinement_interpretation_Tm_refine_651d126562189c73275b3449f62bea25))
  :named refinement_interpretation_Tm_refine_651d126562189c73275b3449f62bea25))
; haseq for Tm_refine_651d126562189c73275b3449f62bea25
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_651d126562189c73275b3449f62bea25))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero Pulse.Lib.Core.iname))))
  :named haseqTm_refine_651d126562189c73275b3449f62bea25))
(declare-fun Pulse.Lib.Core.iname_list (Term) Term)

; xs: list iname {xs << xs} -> inames
(declare-fun Tm_arrow_f5047e2740585254be95e44e1f0f202e () Term)
; kinding_Tm_arrow_f5047e2740585254be95e44e1f0f202e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_f5047e2740585254be95e44e1f0f202e (Tm_type U_zero))
  :named kinding_Tm_arrow_f5047e2740585254be95e44e1f0f202e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(819,20-822,38); use=Pulse.Lib.Core.fsti(819,20-822,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_f5047e2740585254be95e44e1f0f202e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_f5047e2740585254be95e44e1f0f202e))
    :qid Pulse.Lib.Core_pre_typing_Tm_arrow_f5047e2740585254be95e44e1f0f202e))
  :named Pulse.Lib.Core_pre_typing_Tm_arrow_f5047e2740585254be95e44e1f0f202e))
; interpretation_Tm_arrow_f5047e2740585254be95e44e1f0f202e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(819,20-822,38); use=Pulse.Lib.Core.fsti(819,20-822,38)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_f5047e2740585254be95e44e1f0f202e)
     (and
      ;; def=Pulse.Lib.Core.fsti(819,20-822,38); use=Pulse.Lib.Core.fsti(819,20-822,38)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_refine_651d126562189c73275b3449f62bea25)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.inames))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_f5047e2740585254be95e44e1f0f202e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_f5047e2740585254be95e44e1f0f202e))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_f5047e2740585254be95e44e1f0f202e))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_f5047e2740585254be95e44e1f0f202e))
(declare-fun Pulse.Lib.Core.iname_list@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(819,8-819,18); use=Pulse.Lib.Core.fsti(819,8-819,18)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Core.iname_list@tok @x0) (Pulse.Lib.Core.iname_list @x0))
    :pattern ((ApplyTT Pulse.Lib.Core.iname_list@tok @x0))
    :qid token_correspondence_Pulse.Lib.Core.iname_list))
  :named token_correspondence_Pulse.Lib.Core.iname_list))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(819,8-819,18); use=Pulse.Lib.Core.fsti(819,8-819,18)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Core.iname_list@tok Tm_arrow_f5047e2740585254be95e44e1f0f202e))
     ;; def=Pulse.Lib.Core.fsti(819,8-819,18); use=Pulse.Lib.Core.fsti(819,8-819,18)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.Core.iname_list@tok @x1) (Pulse.Lib.Core.iname_list @x1))
       :pattern ((Pulse.Lib.Core.iname_list @x1))
       :qid function_token_typing_Pulse.Lib.Core.iname_list.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Core.iname_list@tok))
    :qid function_token_typing_Pulse.Lib.Core.iname_list))
  :named function_token_typing_Pulse.Lib.Core.iname_list))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(819,8-819,18); use=Pulse.Lib.Core.fsti(819,8-819,18)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_651d126562189c73275b3449f62bea25)
     (HasType (Pulse.Lib.Core.iname_list @x0) Pulse.Lib.Core.inames))
    :pattern ((Pulse.Lib.Core.iname_list @x0))
    :qid typing_Pulse.Lib.Core.iname_list))
  :named typing_Pulse.Lib.Core.iname_list))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Pulse.Lib.Core.inames).
;   (forall (x: Pulse.Lib.Core.inames). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (~(Nil? xs) ==>
;     (forall (b: Pulse.Lib.Core.iname) (b: Prims.list Pulse.Lib.Core.iname). xs == b :: b ==> b << xs
;     ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iname_list’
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
       (HasType @x0 (Prims.pure_post U_zero Pulse.Lib.Core.inames))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Core.fsti(820,2-822,38)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Core.fsti(820,2-822,38)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Core.fsti(820,2-822,38)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fsti(820,2-822,38)
      (and
       (implies
        ;; def=Pulse.Lib.Core.fsti(819,20-819,22); use=Pulse.Lib.Core.fsti(820,8-820,10)
        (and
         ;; def=Pulse.Lib.Core.fsti(819,20-819,22); use=Pulse.Lib.Core.fsti(820,8-820,10)
         (not
          ;; def=Pulse.Lib.Core.fsti(819,20-819,22); use=Pulse.Lib.Core.fsti(820,8-820,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil U_zero Pulse.Lib.Core.iname x_5d68ec1f1ec1847a625ac632c66a517d_0)))
         ;; def=Pulse.Lib.Core.fsti(819,20-819,22); use=Pulse.Lib.Core.fsti(820,8-820,10)
         (not
          ;; def=Pulse.Lib.Core.fsti(819,20-819,22); use=Pulse.Lib.Core.fsti(820,8-820,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons U_zero Pulse.Lib.Core.iname x_5d68ec1f1ec1847a625ac632c66a517d_0))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Core.fsti(820,2-822,38)
        (not
         ;; def=Pulse.Lib.Core.fsti(819,20-819,22); use=Pulse.Lib.Core.fsti(820,8-820,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil U_zero Pulse.Lib.Core.iname x_5d68ec1f1ec1847a625ac632c66a517d_0)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fsti(820,2-822,38)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 Pulse.Lib.Core.iname)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fsti(820,2-822,38)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero Pulse.Lib.Core.iname))
               ;; def=Pulse.Lib.Core.fsti(819,20-822,9); use=Pulse.Lib.Core.fsti(820,8-822,9)
               (=
                x_5d68ec1f1ec1847a625ac632c66a517d_0
                (Prims.Cons U_zero Pulse.Lib.Core.iname @x1 @x2)))
              ;; def=Pulse.Lib.Core.fsti(820,2-822,38); use=Pulse.Lib.Core.fsti(822,33-822,35)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(820,2-822,38); use=Pulse.Lib.Core.fsti(822,33-822,35)
               (Valid
                ;; def=Pulse.Lib.Core.fsti(820,2-822,38); use=Pulse.Lib.Core.fsti(822,33-822,35)
                (Prims.precedes
                 U_zero
                 U_zero
                 (Prims.list U_zero Pulse.Lib.Core.iname)
                 (Prims.list U_zero Pulse.Lib.Core.iname)
                 @x2
                 x_5d68ec1f1ec1847a625ac632c66a517d_0))))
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

; QUERY ID: (Pulse.Lib.Core.iname_list, 1)
; STATUS: unsat
