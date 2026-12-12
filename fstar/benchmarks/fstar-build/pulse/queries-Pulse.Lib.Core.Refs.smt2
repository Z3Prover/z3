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

(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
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
(declare-fun Non_total_Tm_arrow_343256c54cf8d856e37f34da906e5a26 (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_404853dcb488496ddc71066f94b34500 (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a (Term) Term)
(declare-fun Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.Refs.core_pcm_ref () Term)
(declare-fun Pulse.Lib.Core.Refs.null_core_pcm_ref (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun PulseCore.Action.core_ref () Term)
(declare-fun PulseCore.Action.core_ref_null (Dummy_sort) Term)
(declare-fun PulseCore.Action.is_core_ref_null (Term) Term)
(declare-fun PulseCore.BaseHeapSig.disjoint_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.join_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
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
(declare-fun PulseCore.IndirectionTheorySep.mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_invariant (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_invariant@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop () Term)
(declare-fun PulseCore.IndirectionTheorySep.star (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem_of (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics._eq () Term)
(declare-fun PulseCore.InstantiatedSemantics.emp (Dummy_sort) Term)
(declare-fun PulseCore.InstantiatedSemantics.laws (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop () Term)
(declare-fun PulseCore.InstantiatedSemantics.state (Dummy_sort) Term)
(declare-fun PulseCore.InstantiatedSemantics.state0 (Term) Term)
(declare-fun PulseCore.MemoryAlt.full_mem_pred (Universe Term) Term)
(declare-fun PulseCore.MemoryAlt.mem (Universe) Term)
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
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__pred (Universe Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.action (Universe Universe Term Term) Term)
(declare-fun PulseCore.Semantics.associative (Universe Term Term) Term)
(declare-fun PulseCore.Semantics.commutative (Universe Term Term) Term)
(declare-fun PulseCore.Semantics.is_unit (Universe Term Term Term) Term)
(declare-fun PulseCore.Semantics.post (Universe Universe Term Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.state (Universe) Term)
(declare-fun Tm_abs_05431aabec0e0df0542bb859ffa7b48e (Term Universe Term Term) Term)
(declare-fun Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 (Term Universe Term) Term)
(declare-fun Tm_abs_3aa8170202737e077365ca2786b84e2b (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_403f7ffa43db7afe882f75e016abc4cd (Term) Term)
(declare-fun Tm_abs_51d6c4fee5631aa69706cd69108fea55 (Term Universe Term Term) Term)
(declare-fun Tm_abs_6f638d66e8e936f7df8061da26416397 (Term Universe Term) Term)
(declare-fun Tm_abs_707120434cfb363106752296fc3ff3b9 (Term Universe Term Term) Term)
(declare-fun Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c (Term Term) Term)
; _: a -> ens_t s b
(declare-fun
 Tm_arrow_188e938e0b17c6ab4b011bd2241afc94
 (Term Universe Universe Term Term Universe)
 Term)
; p: slprop -> q: (_: mem -> Prims.prop){affine_prop q}
(declare-fun Tm_arrow_34cb5875502fd2b42a35436e470846cd () Term)
; _: pred -> _: s -> Prims.prop
(declare-fun Tm_arrow_5c714bbec93ad99947468818d591a732 (Term Term Universe) Term)
; _: s -> pred
(declare-fun Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 (Term Term Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a -> req_t s
(declare-fun Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 (Term Universe Term Universe) Term)
; p: slprop -> q: slprop -> slprop
(declare-fun Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1 () Term)
; ex: inames -> i: mem -> slprop
(declare-fun Tm_arrow_cbb7ab7206853b2746a1685d10f384e1 () Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_ec3e994bdc546940e36859549984c665 (Term Universe) Term)
; m: mem -> Prims.prop
(declare-fun Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca () Term)
; m: mem -> Prims.GTot Prims.int
(declare-fun Tm_ghost_arrow_187c59c0658a602eceb89a37fb8f4129 () Term)
; _: s -> Prims.GTot Prims.int
(declare-fun Tm_ghost_arrow_493e07a61df422f5e33e54ccb0d22dbd (Term Universe) Term)
(declare-fun
 Tm_refine_0d9045a140507851cf3260e4f727453c
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 (Universe Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_4ca27cd3ef576660b458dcc2474cdfb7 (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_66e4dfc0cec9cf8d471e94db6f2e768e () Term)
(declare-fun Tm_refine_6bd5f4fb06b26eea253f8ecb1ecde664 () Term)
(declare-fun Tm_refine_76f79c571fd1c6934619552678badbcf () Term)
(declare-fun Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b (Term Term) Term)
(declare-fun Tm_refine_90376f373e3a8fc27d05aa8df24bae66 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 (Term) Term)
(declare-fun Tm_refine_bf59097bad3926d435ba6fbc6b23dd50 () Term)
(declare-fun Tm_refine_bfee3778b686fcf14598957384df16da (Term Term) Term)
(declare-fun Tm_refine_f75e9821ae38e795e83d7c021c9ff31c (Universe Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.interp@tok))
  :named @kick_partial_app_27e083c839d0e0ee5fb74d6751e1da14))
; kick_partial_app
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.state0; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.budget@tok))
  :named @kick_partial_app_48f222c13cf5147b3a5d51c14337d0a4))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.star@tok))
  :named @kick_partial_app_84c4af0df15e876c9ac5c75e0cdd3305))
; kick_partial_app
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.state0; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.mem_invariant@tok))
  :named @kick_partial_app_ec44c89be473627e3c723477333821da))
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
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe))
   (! (= 137 (Term_constr_id (PulseCore.Semantics.state @u0)))
    :pattern ((PulseCore.Semantics.state @u0))
    :qid constructor_distinct_PulseCore.Semantics.state))
  :named constructor_distinct_PulseCore.Semantics.state))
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
; Equation for Pulse.Lib.Core.Refs.core_pcm_ref
;;; Fact-ids: Name Pulse.Lib.Core.Refs.core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! (= Pulse.Lib.Core.Refs.core_pcm_ref PulseCore.Action.core_ref)
  :named equation_Pulse.Lib.Core.Refs.core_pcm_ref))
; Equation for Pulse.Lib.Core.Refs.null_core_pcm_ref
;;; Fact-ids: Name Pulse.Lib.Core.Refs.null_core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fst(29,4-29,21); use=Pulse.Lib.Core.Refs.fst(29,4-29,21)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Core.Refs.fst(29,4-29,21); use=Pulse.Lib.Core.Refs.fst(29,4-29,21)
     (Pulse.Lib.Core.Refs.null_core_pcm_ref @u0)
     (PulseCore.Action.core_ref_null Dummy_value))
    :pattern
     (;; def=Pulse.Lib.Core.Refs.fst(29,4-29,21); use=Pulse.Lib.Core.Refs.fst(29,4-29,21)
      (Pulse.Lib.Core.Refs.null_core_pcm_ref @u0))
    :qid equation_Pulse.Lib.Core.Refs.null_core_pcm_ref))
  :named equation_Pulse.Lib.Core.Refs.null_core_pcm_ref))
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
; Equation for Pulse.Lib.Core.slprop
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.slprop PulseCore.InstantiatedSemantics.slprop)
  :named equation_Pulse.Lib.Core.slprop))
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
; Equation for PulseCore.MemoryAlt.mem
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.mem @u0) (PulseCore.BaseHeapSig.mem (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid equation_PulseCore.MemoryAlt.mem))
  :named equation_PulseCore.MemoryAlt.mem))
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
;;; Fact-ids: Name Pulse.Lib.Core.Refs.core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! (HasType Pulse.Lib.Core.Refs.core_pcm_ref (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.Refs.core_pcm_ref))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name PulseCore.Action.core_ref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.core_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Action.core_ref))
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
; haseq for Tm_refine_90376f373e3a8fc27d05aa8df24bae66
;;; Fact-ids: Name PulseCore.Action.is_core_ref_null; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(190,36-190,72); use=PulseCore.Action.fsti(190,36-190,72)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_90376f373e3a8fc27d05aa8df24bae66 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_90376f373e3a8fc27d05aa8df24bae66 @x0))))
    :qid haseqTm_refine_90376f373e3a8fc27d05aa8df24bae66))
  :named haseqTm_refine_90376f373e3a8fc27d05aa8df24bae66))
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
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Semantics.state @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Semantics.state @u0))
    :qid kinding_PulseCore.Semantics.state@tok))
  :named kinding_PulseCore.Semantics.state@tok))
; kinding_Tm_arrow_34cb5875502fd2b42a35436e470846cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_34cb5875502fd2b42a35436e470846cd
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_34cb5875502fd2b42a35436e470846cd))
; kinding_Tm_arrow_5c714bbec93ad99947468818d591a732
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-61,27); use=PulseCore.Semantics.fst(61,10-61,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_5c714bbec93ad99947468818d591a732 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_5c714bbec93ad99947468818d591a732 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_5c714bbec93ad99947468818d591a732))
  :named kinding_Tm_arrow_5c714bbec93ad99947468818d591a732))
; kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(56,2-58,6); use=PulseCore.Semantics.fst(62,13-62,22)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; kinding_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.is_full; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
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
        (Non_total_Tm_arrow_343256c54cf8d856e37f34da906e5a26 @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_343256c54cf8d856e37f34da906e5a26 @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_343256c54cf8d856e37f34da906e5a26.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_343256c54cf8d856e37f34da906e5a26))
  :named non_total_function_typing_Non_total_Tm_arrow_343256c54cf8d856e37f34da906e5a26))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
;;; Fact-ids: Name PulseCore.Action.is_core_ref_null; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(190,36-190,72); use=PulseCore.Action.fsti(190,36-190,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_90376f373e3a8fc27d05aa8df24bae66 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=PulseCore.Action.fsti(190,45-190,70); use=PulseCore.Action.fsti(190,45-190,70)
      (iff
       ;; def=PulseCore.Action.fsti(190,36-190,37); use=PulseCore.Action.fsti(190,45-190,46)
       (BoxBool_proj_0 @x1)
       ;; def=PulseCore.Action.fsti(190,52-190,70); use=PulseCore.Action.fsti(190,52-190,70)
       (= @x2 (PulseCore.Action.core_ref_null Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_90376f373e3a8fc27d05aa8df24bae66 @x2)))
    :qid refinement_interpretation_Tm_refine_90376f373e3a8fc27d05aa8df24bae66))
  :named refinement_interpretation_Tm_refine_90376f373e3a8fc27d05aa8df24bae66))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-78,26); use=PulseCore.IndirectionTheorySep.fsti(75,27-78,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
  :named refinement_kinding_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.is_core_ref_null; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(190,36-190,72); use=PulseCore.Action.fsti(190,36-190,72)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_90376f373e3a8fc27d05aa8df24bae66 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_90376f373e3a8fc27d05aa8df24bae66 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_90376f373e3a8fc27d05aa8df24bae66))
  :named refinement_kinding_Tm_refine_90376f373e3a8fc27d05aa8df24bae66))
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
;;; Fact-ids: Name Pulse.Lib.Core.Refs.core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! (HasType Pulse.Lib.Core.Refs.core_pcm_ref (Tm_type U_zero))
  :named typing_Pulse.Lib.Core.Refs.core_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.null_core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fst(29,4-29,21); use=Pulse.Lib.Core.Refs.fst(29,4-29,21)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.Refs.null_core_pcm_ref @u0) Pulse.Lib.Core.Refs.core_pcm_ref)
    :pattern ((Pulse.Lib.Core.Refs.null_core_pcm_ref @u0))
    :qid typing_Pulse.Lib.Core.Refs.null_core_pcm_ref))
  :named typing_Pulse.Lib.Core.Refs.null_core_pcm_ref))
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
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name PulseCore.Action.core_ref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.core_ref (Tm_type U_zero)) :named typing_PulseCore.Action.core_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Action.core_ref_null; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(189,4-189,17); use=PulseCore.Action.fsti(189,4-189,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.Action.core_ref_null @u0) PulseCore.Action.core_ref)
    :pattern ((PulseCore.Action.core_ref_null @u0))
    :qid typing_PulseCore.Action.core_ref_null))
  :named typing_PulseCore.Action.core_ref_null))
; free var typing
;;; Fact-ids: Name PulseCore.Action.is_core_ref_null; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(190,4-190,20); use=PulseCore.Action.fsti(190,4-190,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Action.core_ref)
     (HasType
      (PulseCore.Action.is_core_ref_null @x0)
      (Tm_refine_90376f373e3a8fc27d05aa8df24bae66 @x0)))
    :pattern ((PulseCore.Action.is_core_ref_null @x0))
    :qid typing_PulseCore.Action.is_core_ref_null))
  :named typing_PulseCore.Action.is_core_ref_null))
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
; Encoding query formula : forall (r: Pulse.Lib.Core.Refs.core_pcm_ref).
;   (* - Could not prove post-condition *)
;   (PulseCore.Action.is_core_ref_null r <==> r == PulseCore.Action.core_ref_null) ==>
;   (PulseCore.Action.is_core_ref_null r <==> r == Pulse.Lib.Core.Refs.null_core_pcm_ref)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_null_core_pcm_ref’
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
       (HasType @x0 Pulse.Lib.Core.Refs.core_pcm_ref)
       ;; def=PulseCore.Action.fsti(190,45-190,70); use=Pulse.Lib.Core.Refs.fst(30,29-30,64)
       (iff
        ;; def=PulseCore.Action.fsti(190,36-190,37); use=Pulse.Lib.Core.Refs.fst(30,29-30,64)
        (BoxBool_proj_0 (PulseCore.Action.is_core_ref_null @x0))
        ;; def=PulseCore.Action.fsti(190,52-190,70); use=Pulse.Lib.Core.Refs.fst(30,29-30,64)
        (= @x0 (PulseCore.Action.core_ref_null Dummy_value))))
      ;; def=Pulse.Lib.Core.Refs.fsti(35,13-35,42); use=Pulse.Lib.Core.Refs.fst(30,29-30,64)
      (or
       label_1
       ;; def=Pulse.Lib.Core.Refs.fsti(35,13-35,42); use=Pulse.Lib.Core.Refs.fst(30,29-30,64)
       (iff
        ;; def=Pulse.Lib.Core.Refs.fsti(35,4-35,5); use=Pulse.Lib.Core.Refs.fst(30,29-30,64)
        (BoxBool_proj_0 (PulseCore.Action.is_core_ref_null @x0))
        ;; def=Pulse.Lib.Core.Refs.fsti(35,20-35,42); use=Pulse.Lib.Core.Refs.fst(30,29-30,64)
        (= @x0 (Pulse.Lib.Core.Refs.null_core_pcm_ref Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.Core.Refs.is_null_core_pcm_ref, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.PCM.Mkpcm (Universe Term Term Term Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm_ (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm_@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc_r (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@comm (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@is_unit (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@p (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@refine (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm__@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@composable (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@one (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@op (Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__one (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op@tok (Universe) Term)
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.Refs.pcm_pts_to (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.Refs.pcm_ref (Term Term) Term)
(declare-fun PulseCore.Action.pts_to (Term Term Term Term) Term)
(declare-fun PulseCore.Action.ref (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.timeless (Term) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{p.composable x y} -> FStar.Pervasives.Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> FStar.Pervasives.Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca (Universe Term Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 167)
  (=
   __@x0
   (FStar.PCM.Mkpcm
    (FStar.PCM.Mkpcm_@0 __@x0)
    (FStar.PCM.Mkpcm_@a __@x0)
    (FStar.PCM.Mkpcm_@p __@x0)
    (FStar.PCM.Mkpcm_@comm __@x0)
    (FStar.PCM.Mkpcm_@assoc __@x0)
    (FStar.PCM.Mkpcm_@assoc_r __@x0)
    (FStar.PCM.Mkpcm_@is_unit __@x0)
    (FStar.PCM.Mkpcm_@refine __@x0)))))
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm_ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (FStar.PCM.Mkpcm_
    (FStar.PCM.Mkpcm__@0 __@x0)
    (FStar.PCM.Mkpcm__@a __@x0)
    (FStar.PCM.Mkpcm__@composable __@x0)
    (FStar.PCM.Mkpcm__@op __@x0)
    (FStar.PCM.Mkpcm__@one __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
  :named @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_436db091fc4b2d56197d3841696181df))
  :named @kick_partial_app_436db091fc4b2d56197d3841696181df))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
  :named @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
  :named @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
  :named @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
  :named @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
  :named @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_b1d19268ee005db70d79125407c35261))
  :named @kick_partial_app_b1d19268ee005db70d79125407c35261))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c5d68eb3438047083f46dbafca626914))
  :named @kick_partial_app_c5d68eb3438047083f46dbafca626914))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
  :named @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
  :named @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
; interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x1 @x3 @x5 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.2))
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x2 @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.PCM.symrel @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x1 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x1 @x3 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x1 @x3 @x5 @x6 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.2))
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= 167 (Term_constr_id (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.PCM.Mkpcm))
  :named constructor_distinct_FStar.PCM.Mkpcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 116 (Term_constr_id (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.PCM.Mkpcm_))
  :named constructor_distinct_FStar.PCM.Mkpcm_))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 106 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm_))
  :named constructor_distinct_FStar.PCM.pcm_))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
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
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x9))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x9 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x9 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x9 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x9 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x9 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid data_elim_FStar.PCM.Mkpcm))
  :named data_elim_FStar.PCM.Mkpcm))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x6))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x6 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid data_elim_FStar.PCM.Mkpcm_))
  :named data_elim_FStar.PCM.Mkpcm_))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x2))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x2 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x2 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x2 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x2 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x2))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm_@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm_@tok))
; Equation for FStar.PCM.lem_assoc_l
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_l))
  :named equation_FStar.PCM.lem_assoc_l))
; Equation for FStar.PCM.lem_assoc_r
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_r))
  :named equation_FStar.PCM.lem_assoc_r))
; Equation for FStar.PCM.lem_commutative
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.lem_commutative @u0 @x1 @x2)
     (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_commutative))
  :named equation_FStar.PCM.lem_commutative))
; Equation for FStar.PCM.lem_is_unit
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_is_unit))
  :named equation_FStar.PCM.lem_is_unit))
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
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
; Equation for Pulse.Lib.Core.Refs.pcm_pts_to
;;; Fact-ids: Name Pulse.Lib.Core.Refs.pcm_pts_to; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fst(32,4-32,14); use=Pulse.Lib.Core.Refs.fst(32,4-32,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.Refs.pcm_pts_to @x0 @x1 @x2 @x3) (PulseCore.Action.pts_to @x0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.Refs.pcm_pts_to @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.Refs.pcm_pts_to))
  :named equation_Pulse.Lib.Core.Refs.pcm_pts_to))
; Equation for Pulse.Lib.Core.Refs.pcm_ref
;;; Fact-ids: Name Pulse.Lib.Core.Refs.pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(37,4-37,11); use=Pulse.Lib.Core.Refs.fsti(37,4-37,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1) Pulse.Lib.Core.Refs.core_pcm_ref)
    :pattern ((Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
    :qid equation_Pulse.Lib.Core.Refs.pcm_ref))
  :named equation_Pulse.Lib.Core.Refs.pcm_ref))
; Equation for PulseCore.Action.ref
;;; Fact-ids: Name PulseCore.Action.ref; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(192,4-192,7); use=PulseCore.Action.fsti(192,4-192,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.Action.ref @x0 @x1) PulseCore.Action.core_ref)
    :pattern ((PulseCore.Action.ref @x0 @x1))
    :qid equation_PulseCore.Action.ref))
  :named equation_PulseCore.Action.ref))
; Equation for PulseCore.InstantiatedSemantics.timeless
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.timeless; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(46,4-46,12); use=PulseCore.InstantiatedSemantics.fst(46,4-46,12)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.timeless @x0)
     (PulseCore.IndirectionTheorySep.timeless @x0))
    :pattern ((PulseCore.InstantiatedSemantics.timeless @x0))
    :qid equation_PulseCore.InstantiatedSemantics.timeless))
  :named equation_PulseCore.InstantiatedSemantics.timeless))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 159 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
    :pattern ((FStar.PCM.pcm_@tok @u0))
    :qid fresh_token_FStar.PCM.pcm_@tok))
  :named fresh_token_FStar.PCM.pcm_@tok))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3))
     (and (is-FStar.PCM.Mkpcm @x1) (= @u2 (FStar.PCM.Mkpcm_@0 @x1)) (= @x3 (FStar.PCM.Mkpcm_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm))
  :named fuel_guarded_inversion_FStar.PCM.pcm))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3))
     (and
      (is-FStar.PCM.Mkpcm_ @x1)
      (= @u2 (FStar.PCM.Mkpcm__@0 @x1))
      (= @x3 (FStar.PCM.Mkpcm__@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm_))
  :named fuel_guarded_inversion_FStar.PCM.pcm_))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0)
     (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__op@tok @u0)
     (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; haseq for Tm_refine_008234c63858379db49cc5ea2545247b
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_008234c63858379db49cc5ea2545247b))
  :named haseqTm_refine_008234c63858379db49cc5ea2545247b))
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
; haseq for Tm_refine_b12092c65c1c48799fb8f0642b431935
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
  :named haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
; haseq for Tm_refine_b36aec17ab518ffeb2440b8fbbd36093
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; haseq for Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; haseq for Tm_refine_b8db5a672f5081a8d8af76d8f5919128
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
; haseq for Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))))
    :qid haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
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
; haseq for Tm_refine_e999f29571cb29862018b18f47c1eeaf
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
; haseq for Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm@tok @u0))
     :pattern ((FStar.PCM.pcm@tok @u0))
     :qid kinding_FStar.PCM.pcm@tok))
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm @u0 @x1))
     :qid kinding_FStar.PCM.pcm@tok.1)))
  :named kinding_FStar.PCM.pcm@tok))
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm_@tok @u0))
     :pattern ((FStar.PCM.pcm_@tok @u0))
     :qid kinding_FStar.PCM.pcm_@tok))
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm_ @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm_ @u0 @x1))
     :qid kinding_FStar.PCM.pcm_@tok.1)))
  :named kinding_FStar.PCM.pcm_@tok))
; kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.Mkpcm__@composable @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@composable))
  :named proj_equation_FStar.PCM.Mkpcm__@composable))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) (FStar.PCM.Mkpcm__@one @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@one))
  :named proj_equation_FStar.PCM.Mkpcm__@one))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2) (FStar.PCM.Mkpcm__@op @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@op))
  :named proj_equation_FStar.PCM.Mkpcm__@op))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@0 (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @u0)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@0))
  :named projection_inverse_FStar.PCM.Mkpcm_@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@a (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x1)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@a))
  :named projection_inverse_FStar.PCM.Mkpcm_@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x4)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc_r (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x5)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@comm (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x3)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@comm))
  :named projection_inverse_FStar.PCM.Mkpcm_@comm))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@is_unit (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x6)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@is_unit))
  :named projection_inverse_FStar.PCM.Mkpcm_@is_unit))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@p (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x2)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@p))
  :named projection_inverse_FStar.PCM.Mkpcm_@p))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@refine (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x7)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@refine))
  :named projection_inverse_FStar.PCM.Mkpcm_@refine))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@0 (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@0))
  :named projection_inverse_FStar.PCM.Mkpcm__@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@a (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@a))
  :named projection_inverse_FStar.PCM.Mkpcm__@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@composable (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@composable))
  :named projection_inverse_FStar.PCM.Mkpcm__@composable))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@one (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@one))
  :named projection_inverse_FStar.PCM.Mkpcm__@one))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@op (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@op))
  :named projection_inverse_FStar.PCM.Mkpcm__@op))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(56,2-59,46)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(56,2-56,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6)))
           ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.PCM.fst(56,2-56,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
               @x5))
             @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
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
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(64,2-65,27)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(64,2-64,7)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
           (Valid
            ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4)))
           ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.PCM.fst(64,2-64,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4))
            @x5))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x6))
      ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
          @x6))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
      (Valid
       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(38,4-38,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(38,4-38,9)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(38,4-38,9)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             @x6)
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
             @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x3 @u2))
      ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.PCM.fst(24,48-24,78)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x3) (HasType @x5 @x3))
         ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.PCM.fst(24,61-24,77)
         (iff
          ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
          (Valid
           ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
          (Valid
           ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
           (ApplyTT (ApplyTT @x1 @x5) @x4))))
        :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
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
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x6)
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(45,2-47,48)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(45,2-45,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7))
           ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.PCM.fst(45,2-45,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
              @x7))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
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
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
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
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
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
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid subterm_ordering_FStar.PCM.Mkpcm))
  :named subterm_ordering_FStar.PCM.Mkpcm))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid subterm_ordering_FStar.PCM.Mkpcm_))
  :named subterm_ordering_FStar.PCM.Mkpcm_))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm@tok @u0) @x1) (FStar.PCM.pcm @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm@tok))
  :named token_correspondence_FStar.PCM.pcm@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm_@tok @u0) @x1) (FStar.PCM.pcm_ @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm_@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm_@tok))
  :named token_correspondence_FStar.PCM.pcm_@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.symrel @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named typing_FStar.PCM.__proj__Mkpcm___item__composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) @x1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__one))
  :named typing_FStar.PCM.__proj__Mkpcm___item__one))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
      (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u0 @x2)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named typing_FStar.PCM.__proj__Mkpcm___item__op))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_l))
  :named typing_FStar.PCM.lem_assoc_l))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_r))
  :named typing_FStar.PCM.lem_assoc_r))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_commutative @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_commutative))
  :named typing_FStar.PCM.lem_commutative))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_is_unit))
  :named typing_FStar.PCM.lem_is_unit))
; free var typing
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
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
;;; Fact-ids: Name Pulse.Lib.Core.Refs.pcm_pts_to; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fst(32,4-32,14); use=Pulse.Lib.Core.Refs.fst(32,4-32,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
      (HasType @x2 (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
      (HasType @x3 @x0))
     (HasType (Pulse.Lib.Core.Refs.pcm_pts_to @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.Refs.pcm_pts_to @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.Refs.pcm_pts_to))
  :named typing_Pulse.Lib.Core.Refs.pcm_pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(37,4-37,11); use=Pulse.Lib.Core.Refs.fsti(37,4-37,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0)))
     (HasType (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
    :qid typing_Pulse.Lib.Core.Refs.pcm_ref))
  :named typing_Pulse.Lib.Core.Refs.pcm_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Action.pts_to; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(199,4-199,10); use=PulseCore.Action.fsti(199,4-199,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
      (HasType @x2 (PulseCore.Action.ref @x0 @x1))
      (HasType @x3 @x0))
     (HasType (PulseCore.Action.pts_to @x0 @x1 @x2 @x3) PulseCore.InstantiatedSemantics.slprop))
    :pattern ((PulseCore.Action.pts_to @x0 @x1 @x2 @x3))
    :qid typing_PulseCore.Action.pts_to))
  :named typing_PulseCore.Action.pts_to))
; free var typing
;;; Fact-ids: Name PulseCore.Action.ref; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(192,4-192,7); use=PulseCore.Action.fsti(192,4-192,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0)))
     (HasType (PulseCore.Action.ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((PulseCore.Action.ref @x0 @x1))
    :qid typing_PulseCore.Action.ref))
  :named typing_PulseCore.Action.ref))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.timeless; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(46,4-46,12); use=PulseCore.InstantiatedSemantics.fst(46,4-46,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
     (HasType (PulseCore.InstantiatedSemantics.timeless @x0) Prims.prop))
    :pattern ((PulseCore.InstantiatedSemantics.timeless @x0))
    :qid typing_PulseCore.InstantiatedSemantics.timeless))
  :named typing_PulseCore.InstantiatedSemantics.timeless))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (r: Pulse.Lib.Core.Refs.pcm_ref p) (v: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Core.Refs.pcm_pts_to r v) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         PulseCore.InstantiatedSemantics.timeless (PulseCore.Action.pts_to r v) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_pcm_pts_to’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.Core.Refs.fsti(55,8-55,35); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
              (or
               label_2
               ;; def=Pulse.Lib.Core.Refs.fsti(55,8-55,35); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
               (Valid
                ;; def=Pulse.Lib.Core.Refs.fsti(55,8-55,35); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Core.Refs.pcm_pts_to @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=PulseCore.Action.fsti(206,8-206,31); use=Pulse.Lib.Core.Refs.fst(34,53-34,68)
             (Valid
              ;; def=PulseCore.Action.fsti(206,8-206,31); use=Pulse.Lib.Core.Refs.fst(34,53-34,68)
              (PulseCore.InstantiatedSemantics.timeless (PulseCore.Action.pts_to @x0 @x1 @x2 @x3))))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(34,36-34,78)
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

; QUERY ID: (Pulse.Lib.Core.Refs.timeless_pcm_pts_to, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.Refs.is_null_core_pcm_ref (Term) Term)
(declare-fun Pulse.Lib.Core.Refs.pcm_ref_null (Term Term) Term)
(declare-fun Tm_refine_f2140d74956667500252d9542085ec49 (Term) Term)
; Equation for Pulse.Lib.Core.Refs.is_null_core_pcm_ref
;;; Fact-ids: Name Pulse.Lib.Core.Refs.is_null_core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fst(30,4-30,24); use=Pulse.Lib.Core.Refs.fst(30,4-30,24)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.Refs.is_null_core_pcm_ref @x0) (PulseCore.Action.is_core_ref_null @x0))
    :pattern ((Pulse.Lib.Core.Refs.is_null_core_pcm_ref @x0))
    :qid equation_Pulse.Lib.Core.Refs.is_null_core_pcm_ref))
  :named equation_Pulse.Lib.Core.Refs.is_null_core_pcm_ref))
; Equation for Pulse.Lib.Core.Refs.pcm_ref_null
;;; Fact-ids: Name Pulse.Lib.Core.Refs.pcm_ref_null; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(60,4-60,16); use=Pulse.Lib.Core.Refs.fsti(60,4-60,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.Refs.pcm_ref_null @x0 @x1)
     (Pulse.Lib.Core.Refs.null_core_pcm_ref Dummy_value))
    :pattern ((Pulse.Lib.Core.Refs.pcm_ref_null @x0 @x1))
    :qid equation_Pulse.Lib.Core.Refs.pcm_ref_null))
  :named equation_Pulse.Lib.Core.Refs.pcm_ref_null))
; haseq for Tm_refine_f2140d74956667500252d9542085ec49
;;; Fact-ids: Name Pulse.Lib.Core.Refs.is_null_core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(35,4-35,44); use=Pulse.Lib.Core.Refs.fst(30,4-30,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f2140d74956667500252d9542085ec49 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f2140d74956667500252d9542085ec49 @x0))))
    :qid haseqTm_refine_f2140d74956667500252d9542085ec49))
  :named haseqTm_refine_f2140d74956667500252d9542085ec49))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.Refs.is_null_core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(35,4-35,44); use=Pulse.Lib.Core.Refs.fst(30,4-30,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f2140d74956667500252d9542085ec49 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.Core.Refs.fsti(35,13-35,42); use=Pulse.Lib.Core.Refs.fst(30,4-30,24)
      (iff
       ;; def=Pulse.Lib.Core.Refs.fsti(35,4-35,5); use=Pulse.Lib.Core.Refs.fst(30,4-30,24)
       (BoxBool_proj_0 @x1)
       ;; def=Pulse.Lib.Core.Refs.fsti(35,20-35,42); use=Pulse.Lib.Core.Refs.fst(30,4-30,24)
       (= @x2 (Pulse.Lib.Core.Refs.null_core_pcm_ref Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f2140d74956667500252d9542085ec49 @x2)))
    :qid refinement_interpretation_Tm_refine_f2140d74956667500252d9542085ec49))
  :named refinement_interpretation_Tm_refine_f2140d74956667500252d9542085ec49))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.Refs.is_null_core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(35,4-35,44); use=Pulse.Lib.Core.Refs.fst(30,4-30,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f2140d74956667500252d9542085ec49 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f2140d74956667500252d9542085ec49 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f2140d74956667500252d9542085ec49))
  :named refinement_kinding_Tm_refine_f2140d74956667500252d9542085ec49))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.is_null_core_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fst(30,4-30,24); use=Pulse.Lib.Core.Refs.fst(30,4-30,24)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.Refs.core_pcm_ref)
     (HasType
      (Pulse.Lib.Core.Refs.is_null_core_pcm_ref @x0)
      (Tm_refine_f2140d74956667500252d9542085ec49 @x0)))
    :pattern ((Pulse.Lib.Core.Refs.is_null_core_pcm_ref @x0))
    :qid typing_Pulse.Lib.Core.Refs.is_null_core_pcm_ref))
  :named typing_Pulse.Lib.Core.Refs.is_null_core_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.pcm_ref_null; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(60,4-60,16); use=Pulse.Lib.Core.Refs.fsti(60,4-60,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0)))
     (HasType (Pulse.Lib.Core.Refs.pcm_ref_null @x0 @x1) (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1)))
    :pattern ((Pulse.Lib.Core.Refs.pcm_ref_null @x0 @x1))
    :qid typing_Pulse.Lib.Core.Refs.pcm_ref_null))
  :named typing_Pulse.Lib.Core.Refs.pcm_ref_null))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (r: Pulse.Lib.Core.Refs.pcm_ref p).
;   (* - Could not prove post-condition *)
;   (Pulse.Lib.Core.Refs.is_null_core_pcm_ref r <==> r == Pulse.Lib.Core.Refs.null_core_pcm_ref) ==>
;   (Pulse.Lib.Core.Refs.is_null_core_pcm_ref r <==> r == Pulse.Lib.Core.Refs.pcm_ref_null p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_pcm_ref_null’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
       ;; def=Pulse.Lib.Core.Refs.fsti(35,13-35,42); use=Pulse.Lib.Core.Refs.fsti(71,2-71,24)
       (iff
        ;; def=Pulse.Lib.Core.Refs.fsti(35,4-35,5); use=Pulse.Lib.Core.Refs.fsti(71,2-71,24)
        (BoxBool_proj_0 (Pulse.Lib.Core.Refs.is_null_core_pcm_ref @x2))
        ;; def=Pulse.Lib.Core.Refs.fsti(35,20-35,42); use=Pulse.Lib.Core.Refs.fsti(71,2-71,24)
        (= @x2 (Pulse.Lib.Core.Refs.null_core_pcm_ref Dummy_value))))
      ;; def=Pulse.Lib.Core.Refs.fsti(70,11-70,37); use=Pulse.Lib.Core.Refs.fsti(71,2-71,24)
      (or
       label_1
       ;; def=Pulse.Lib.Core.Refs.fsti(70,11-70,37); use=Pulse.Lib.Core.Refs.fsti(71,2-71,24)
       (iff
        ;; def=Pulse.Lib.Core.Refs.fsti(70,2-70,3); use=Pulse.Lib.Core.Refs.fsti(71,2-71,24)
        (BoxBool_proj_0 (Pulse.Lib.Core.Refs.is_null_core_pcm_ref @x2))
        ;; def=Pulse.Lib.Core.Refs.fsti(70,18-70,37); use=Pulse.Lib.Core.Refs.fsti(71,2-71,24)
        (= @x2 (Pulse.Lib.Core.Refs.pcm_ref_null @x0 @x1)))))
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

; QUERY ID: (Pulse.Lib.Core.Refs.is_pcm_ref_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.frame_compatible (Universe Term Term Term Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Tm_abs_5e34088d98854349f5dae273d3b32bf5 (Term Universe Term Term Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; v: a{FStar.PCM.compatible p x v}   -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})
(declare-fun Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 (Term Term Term) Term)
(declare-fun Tm_refine_288b5263d3f444bbe97f69b0495e7f3f (Term Term Term) Term)
(declare-fun Tm_refine_2938df0be801376734534e8879beb538 (Term Term Term Term) Term)
(declare-fun Tm_refine_b3be515311eee7f08aff94811f4ec7b1 (Term Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0188c35ba3956c60a28b023493638fb7))
  :named @kick_partial_app_0188c35ba3956c60a28b023493638fb7))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
  :named @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.sel_v; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_1a06553f91865bb843a93bf80dfb244d))
  :named @kick_partial_app_1a06553f91865bb843a93bf80dfb244d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.alloc_action; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_1a272966e2db822ea1114c76f8aefa1e))
  :named @kick_partial_app_1a272966e2db822ea1114c76f8aefa1e))
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.ghost_read; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_203e68d1a0314ac3cf3d886b18e57f6d))
  :named @kick_partial_app_203e68d1a0314ac3cf3d886b18e57f6d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.ghost_read; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_2ac233f1c6cee97e3f786bdcb19aafc3))
  :named @kick_partial_app_2ac233f1c6cee97e3f786bdcb19aafc3))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_subframe; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
  :named @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.upd_action; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.read; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_794e59a8c3f07151669821a9246cf45f))
  :named @kick_partial_app_794e59a8c3f07151669821a9246cf45f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.compose_frame_preserving_updates; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_82b53343c57e4526ce04778d45967c33))
  :named @kick_partial_app_82b53343c57e4526ce04778d45967c33))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.no_op_is_frame_preserving; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
  :named @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.ghost_extend; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_c39076fa290e29366cca205f10ef6c9e))
  :named @kick_partial_app_c39076fa290e29366cca205f10ef6c9e))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Action.alloc; Namespace PulseCore.Action
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_d097489f0f849a80a71bc5d83f9445e5))
  :named @kick_partial_app_d097489f0f849a80a71bc5d83f9445e5))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
  :named @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.select_refine; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e75b4260aba9d821ad83dad6f04acda1))
  :named @kick_partial_app_e75b4260aba9d821ad83dad6f04acda1))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap2.ghost_read; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e868b1b2bbc93b3dfd243e3dd043f84b))
  :named @kick_partial_app_e868b1b2bbc93b3dfd243e3dd043f84b))
; interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
; interpretation_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-234,57); use=PulseCore.Action.fsti(232,8-234,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x1 @x2 @x3))
     ;; def=PulseCore.Action.fsti(232,8-234,57); use=PulseCore.Action.fsti(232,8-234,57)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x1 @x2 @x3))
        (HasType (ApplyTT @x0 @x4) (Tm_refine_2938df0be801376734534e8879beb538 @x1 @x2 @x4 @x3)))
       :pattern ((ApplyTT @x0 @x4))
       :qid PulseCore.Action_interpretation_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x1 @x2 @x3)))
    :qid PulseCore.Action_interpretation_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5))
  :named PulseCore.Action_interpretation_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.PCM.compatible))
  :named defn_equation_FStar.PCM.compatible))
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.PCM.frame_compatible))
  :named defn_equation_FStar.PCM.frame_compatible))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid equation_FStar.PCM.compatible.1)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.compatible))
  :named equation_FStar.PCM.compatible))
; Equation for FStar.PCM.composable
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.composable))
  :named equation_FStar.PCM.composable))
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid equation_FStar.PCM.frame_compatible.1)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.PCM.frame_compatible))
  :named equation_FStar.PCM.frame_compatible))
; Equation for FStar.PCM.op
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.op))
  :named equation_FStar.PCM.op))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0)
     (Tm_arrow_332060865f066facd747a5d9fce4066e @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
; haseq for Tm_refine_288b5263d3f444bbe97f69b0495e7f3f
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-232,29); use=PulseCore.Action.fsti(232,8-232,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x0 @x1 @x2)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ U_zero))) @x0)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x0 @x1 @x2))))
    :qid haseqTm_refine_288b5263d3f444bbe97f69b0495e7f3f))
  :named haseqTm_refine_288b5263d3f444bbe97f69b0495e7f3f))
; haseq for Tm_refine_2938df0be801376734534e8879beb538
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(233,16-234,57); use=PulseCore.Action.fsti(233,16-234,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_2938df0be801376734534e8879beb538 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ U_zero))) @x0)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_2938df0be801376734534e8879beb538 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2938df0be801376734534e8879beb538))
  :named haseqTm_refine_2938df0be801376734534e8879beb538))
; haseq for Tm_refine_b3be515311eee7f08aff94811f4ec7b1
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(235,6-235,43); use=PulseCore.Action.fsti(235,6-235,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x2)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ U_zero))) @x0)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x2))))
    :qid haseqTm_refine_b3be515311eee7f08aff94811f4ec7b1))
  :named haseqTm_refine_b3be515311eee7f08aff94811f4ec7b1))
; haseq for Tm_refine_e4bacacd37ffee86dbfec609a586dee4
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
; interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)))
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 @x6 @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 @x6 @x0)))))
    :pattern ((ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
; interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (FStar.PCM.composable @u2 @x1 @x3 @x4 @x0)
      (Prims.eq2 @u2 @x1 (FStar.PCM.op @u2 @x1 @x3 @x0 @x4) @x5)))
    :pattern ((ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-234,57); use=PulseCore.Action.fsti(232,8-234,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid kinding_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5))
  :named kinding_Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
  :named l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
  :named l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-232,29); use=PulseCore.Action.fsti(232,8-232,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=PulseCore.Action.fsti(232,12-232,28); use=PulseCore.Action.fsti(232,12-232,28)
      (Valid
       ;; def=PulseCore.Action.fsti(232,12-232,28); use=PulseCore.Action.fsti(232,12-232,28)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ U_zero)))
        @x2
        @x3
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x2 @x4)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_288b5263d3f444bbe97f69b0495e7f3f))
  :named refinement_interpretation_Tm_refine_288b5263d3f444bbe97f69b0495e7f3f))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(233,16-234,57); use=PulseCore.Action.fsti(233,16-234,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2938df0be801376734534e8879beb538 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=PulseCore.Action.fsti(233,21-233,37); use=PulseCore.Action.fsti(233,21-233,37)
      (Valid
       ;; def=PulseCore.Action.fsti(233,21-233,37); use=PulseCore.Action.fsti(233,21-233,37)
       (FStar.PCM.compatible (U_succ (U_succ (U_succ U_zero))) @x2 @x3 @x1 @x4))
      ;; def=PulseCore.Action.fsti(234,21-234,55); use=PulseCore.Action.fsti(234,21-234,55)
      (Valid
       ;; def=PulseCore.Action.fsti(234,21-234,55); use=PulseCore.Action.fsti(234,21-234,55)
       (FStar.PCM.frame_compatible (U_succ (U_succ (U_succ U_zero))) @x2 @x3 @x5 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2938df0be801376734534e8879beb538 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2938df0be801376734534e8879beb538))
  :named refinement_interpretation_Tm_refine_2938df0be801376734534e8879beb538))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(235,6-235,43); use=PulseCore.Action.fsti(235,6-235,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=PulseCore.Action.fsti(235,11-235,27); use=PulseCore.Action.fsti(235,11-235,27)
      (Valid
       ;; def=PulseCore.Action.fsti(235,11-235,27); use=PulseCore.Action.fsti(235,11-235,27)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ U_zero)))
        @x2
        @x3
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x2 @x4)
        @x1))
      ;; def=PulseCore.Action.fsti(235,31-235,41); use=PulseCore.Action.fsti(235,31-235,41)
      (Valid
       ;; def=PulseCore.Action.fsti(235,31-235,41); use=PulseCore.Action.fsti(235,31-235,41)
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero)))) @x2)
         @x3)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b3be515311eee7f08aff94811f4ec7b1))
  :named refinement_interpretation_Tm_refine_b3be515311eee7f08aff94811f4ec7b1))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
      (Valid
       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
       (FStar.PCM.composable @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(232,8-232,29); use=PulseCore.Action.fsti(232,8-232,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_288b5263d3f444bbe97f69b0495e7f3f @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_288b5263d3f444bbe97f69b0495e7f3f))
  :named refinement_kinding_Tm_refine_288b5263d3f444bbe97f69b0495e7f3f))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(233,16-234,57); use=PulseCore.Action.fsti(233,16-234,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_2938df0be801376734534e8879beb538 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_2938df0be801376734534e8879beb538 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_2938df0be801376734534e8879beb538))
  :named refinement_kinding_Tm_refine_2938df0be801376734534e8879beb538))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.read; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(235,6-235,43); use=PulseCore.Action.fsti(235,6-235,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_b3be515311eee7f08aff94811f4ec7b1))
  :named refinement_kinding_Tm_refine_b3be515311eee7f08aff94811f4ec7b1))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__p))
  :named typing_FStar.PCM.__proj__Mkpcm__item__p))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
      (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named typing_FStar.PCM.__proj__Mkpcm__item__refine))
; free var typing
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.compatible))
  :named typing_FStar.PCM.compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.composable))
  :named typing_FStar.PCM.composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased @u0 @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1))
     (HasType (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.PCM.frame_compatible))
  :named typing_FStar.PCM.frame_compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (HasType (FStar.PCM.op @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.op))
  :named typing_FStar.PCM.op))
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
; typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
; typing_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
(push) ;; push{1
(declare-fun label_1 () Bool)






; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.Core.Refs.pcm_ref p)
;   (x: FStar.Ghost.erased a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;   (* - Could not prove post-condition *)
;   FStar.PCM.compatible p x v /\ p.refine v ==> FStar.PCM.compatible p x v
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.Lib.Core.Refs.read’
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
   ;; def=Pulse.Lib.Core.Refs.fsti(91,0-101,34); use=Pulse.Lib.Core.Refs.fsti(91,0-101,34)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x3))
       (HasType @x5 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))
       ;; def=Pulse.Lib.Core.Refs.fsti(99,11-99,27); use=Pulse.Lib.Core.Refs.fsti(101,31-101,32)
       (Valid
        ;; def=Pulse.Lib.Core.Refs.fsti(99,11-99,27); use=Pulse.Lib.Core.Refs.fsti(101,31-101,32)
        (FStar.PCM.compatible
         (U_succ (U_succ (U_succ U_zero)))
         @x0
         @x1
         (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
         @x5))
       ;; def=Pulse.Lib.Core.Refs.fsti(99,31-99,41); use=Pulse.Lib.Core.Refs.fsti(101,31-101,32)
       (Valid
        ;; def=Pulse.Lib.Core.Refs.fsti(99,31-99,41); use=Pulse.Lib.Core.Refs.fsti(101,31-101,32)
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero)))) @x0)
          @x1)
         @x5)))
      ;; def=Pulse.Lib.Core.Refs.fsti(96,12-96,28); use=Pulse.Lib.Core.Refs.fsti(101,31-101,32)
      (or
       label_1
       ;; def=Pulse.Lib.Core.Refs.fsti(96,12-96,28); use=Pulse.Lib.Core.Refs.fsti(101,31-101,32)
       (Valid
        ;; def=Pulse.Lib.Core.Refs.fsti(96,12-96,28); use=Pulse.Lib.Core.Refs.fsti(101,31-101,32)
        (FStar.PCM.compatible
         (U_succ (U_succ (U_succ U_zero)))
         @x0
         @x1
         (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
         @x5))))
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

; QUERY ID: (Pulse.Lib.Core.Refs.read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)









; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.Core.Refs.pcm_ref p)
;   (x: FStar.Ghost.erased a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y}))).
;   (forall (v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;       (* - Could not prove post-condition *)
;       FStar.PCM.compatible p x v /\ p.refine v ==> FStar.PCM.compatible p x v) /\
;   (forall (v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;       (* - Could not prove post-condition *)
;       FStar.PCM.compatible p x v /\ p.refine v ==> FStar.PCM.compatible p x v)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let read’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x3)))
      ;; def=Pulse.Lib.Core.Refs.fst(58,2-58,30); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
      (and
       ;; def=Pulse.Lib.Core.Refs.fst(58,2-58,30); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))
           ;; def=Pulse.Lib.Core.Refs.fst(55,11-55,27); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
           (Valid
            ;; def=Pulse.Lib.Core.Refs.fst(55,11-55,27); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
            (FStar.PCM.compatible
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             @x1
             (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
             @x5))
           ;; def=Pulse.Lib.Core.Refs.fst(55,31-55,41); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
           (Valid
            ;; def=Pulse.Lib.Core.Refs.fst(55,31-55,41); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
               @x0)
              @x1)
             @x5)))
          ;; def=Pulse.Lib.Core.Refs.fst(52,12-52,28); use=Pulse.Lib.Core.Refs.fst(57,30-57,31)
          (or
           label_1
           ;; def=Pulse.Lib.Core.Refs.fst(52,12-52,28); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
           (Valid
            ;; def=Pulse.Lib.Core.Refs.fst(52,12-52,28); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
            (FStar.PCM.compatible
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             @x1
             (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
             @x5))))
         :qid @query.1))
       ;; def=Pulse.Lib.Core.Refs.fst(58,2-58,30); use=Pulse.Lib.Core.Refs.fst(58,2-58,30)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))
           ;; def=PulseCore.Atomic.fsti(346,18-346,34); use=Pulse.Lib.Core.Refs.fst(58,19-58,23)
           (Valid
            ;; def=PulseCore.Atomic.fsti(346,18-346,34); use=Pulse.Lib.Core.Refs.fst(58,19-58,23)
            (FStar.PCM.compatible
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             @x1
             (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
             @x5))
           ;; def=PulseCore.Atomic.fsti(346,38-346,48); use=Pulse.Lib.Core.Refs.fst(58,19-58,23)
           (Valid
            ;; def=PulseCore.Atomic.fsti(346,38-346,48); use=Pulse.Lib.Core.Refs.fst(58,19-58,23)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
               @x0)
              @x1)
             @x5)))
          ;; def=Pulse.Lib.Core.Refs.fst(52,12-52,28); use=PulseCore.Atomic.fsti(350,26-350,27)
          (or
           label_2
           ;; def=Pulse.Lib.Core.Refs.fst(52,12-52,28); use=Pulse.Lib.Core.Refs.fst(58,19-58,23)
           (Valid
            ;; def=Pulse.Lib.Core.Refs.fst(52,12-52,28); use=Pulse.Lib.Core.Refs.fst(58,19-58,23)
            (FStar.PCM.compatible
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             @x1
             (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
             @x5))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.Refs.read, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b (Term Term Term) Term)
; haseq for Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b
;;; Fact-ids: Name PulseCore.Action.share; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(258,4-258,51); use=PulseCore.Action.fsti(258,4-258,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x2))))
    :qid haseqTm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
  :named haseqTm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.share; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(258,4-258,51); use=PulseCore.Action.fsti(258,4-258,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x2))
      ;; def=PulseCore.Action.fsti(258,29-258,49); use=PulseCore.Action.fsti(258,29-258,49)
      (Valid
       ;; def=PulseCore.Action.fsti(258,29-258,49); use=PulseCore.Action.fsti(258,29-258,49)
       (FStar.PCM.composable
        (U_succ (U_succ (U_succ U_zero)))
        @x2
        @x3
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x2 @x4)
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x2 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
  :named refinement_interpretation_Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.share; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(258,4-258,51); use=PulseCore.Action.fsti(258,4-258,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
  :named refinement_kinding_Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: Pulse.Lib.Core.Refs.pcm_ref pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a {FStar.PCM.composable pcm v0 v1})
;   (any_result: a).
;   v0 == any_result ==> (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.Lib.Core.Refs.share’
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
   ;; def=Pulse.Lib.Core.Refs.fsti(113,0-122,49); use=Pulse.Lib.Core.Refs.fsti(113,0-122,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x3))
       (HasType @x5 @x0)
       ;; def=FStar.PCM.fst(85,33-85,34); use=Pulse.Lib.Core.Refs.fsti(114,8-122,49)
       (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x5))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.Refs.fsti(114,8-122,49)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,38-85,61); use=Pulse.Lib.Core.Refs.fsti(121,23-121,33)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x6))
         ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(121,31-121,33)
         (or
          label_1
          ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(121,31-121,33)
          (Valid
           ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(121,31-121,33)
           (FStar.PCM.composable
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (Pulse.Lib.Core.Refs.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: Pulse.Lib.Core.Refs.pcm_ref pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a)
;   (_: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     v0 == any_result ==>
;     (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.Lib.Core.Refs.gather’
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
   ;; def=Pulse.Lib.Core.Refs.fsti(125,0-134,42); use=Pulse.Lib.Core.Refs.fsti(125,0-134,42)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.pcm_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType
        @x5
        (Prims.squash
         (FStar.PCM.composable
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          @x1
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.Refs.fsti(134,14-134,41)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,33-85,34); use=Pulse.Lib.Core.Refs.fsti(134,14-134,41)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x6))
         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.Refs.fsti(134,14-134,41)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x0)
             ;; def=FStar.PCM.fst(85,38-85,61); use=Pulse.Lib.Core.Refs.fsti(134,28-134,40)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x7))
            ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(134,38-134,40)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(134,38-134,40)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(134,38-134,40)
              (FStar.PCM.composable
               (U_succ (U_succ (U_succ U_zero)))
               @x0
               @x1
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (Pulse.Lib.Core.Refs.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.Refs.core_ghost_pcm_ref () Term)
(declare-fun Pulse.Lib.Core.Refs.ghost_pcm_pts_to (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.Refs.ghost_pcm_ref (Term Term) Term)
(declare-fun PulseCore.Action.core_ghost_ref () Term)
(declare-fun PulseCore.Action.ghost_pts_to (Term Term Term Term) Term)
(declare-fun PulseCore.Action.ghost_ref (Term Term) Term)
; Equation for Pulse.Lib.Core.Refs.core_ghost_pcm_ref
;;; Fact-ids: Name Pulse.Lib.Core.Refs.core_ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! (= Pulse.Lib.Core.Refs.core_ghost_pcm_ref PulseCore.Action.core_ghost_ref)
  :named equation_Pulse.Lib.Core.Refs.core_ghost_pcm_ref))
; Equation for Pulse.Lib.Core.Refs.ghost_pcm_pts_to
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pcm_pts_to; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fst(81,4-81,20); use=Pulse.Lib.Core.Refs.fst(81,4-81,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3)
     (PulseCore.Action.ghost_pts_to @x0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.Refs.ghost_pcm_pts_to))
  :named equation_Pulse.Lib.Core.Refs.ghost_pcm_pts_to))
; Equation for Pulse.Lib.Core.Refs.ghost_pcm_ref
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(142,4-142,17); use=Pulse.Lib.Core.Refs.fsti(142,4-142,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1) Pulse.Lib.Core.Refs.core_ghost_pcm_ref)
    :pattern ((Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
    :qid equation_Pulse.Lib.Core.Refs.ghost_pcm_ref))
  :named equation_Pulse.Lib.Core.Refs.ghost_pcm_ref))
; Equation for PulseCore.Action.ghost_ref
;;; Fact-ids: Name PulseCore.Action.ghost_ref; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(313,4-313,13); use=PulseCore.Action.fsti(313,4-313,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.Action.ghost_ref @x0 @x1) PulseCore.Action.core_ghost_ref)
    :pattern ((PulseCore.Action.ghost_ref @x0 @x1))
    :qid equation_PulseCore.Action.ghost_ref))
  :named equation_PulseCore.Action.ghost_ref))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.core_ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! (HasType Pulse.Lib.Core.Refs.core_ghost_pcm_ref (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.Refs.core_ghost_pcm_ref))
; function token typing
;;; Fact-ids: Name PulseCore.Action.core_ghost_ref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.core_ghost_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Action.core_ghost_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.core_ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! (HasType Pulse.Lib.Core.Refs.core_ghost_pcm_ref (Tm_type U_zero))
  :named typing_Pulse.Lib.Core.Refs.core_ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pcm_pts_to; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fst(81,4-81,20); use=Pulse.Lib.Core.Refs.fst(81,4-81,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
      (HasType @x2 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
      (HasType @x3 @x0))
     (HasType (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.Refs.ghost_pcm_pts_to))
  :named typing_Pulse.Lib.Core.Refs.ghost_pcm_pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(142,4-142,17); use=Pulse.Lib.Core.Refs.fsti(142,4-142,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0)))
     (HasType (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
    :qid typing_Pulse.Lib.Core.Refs.ghost_pcm_ref))
  :named typing_Pulse.Lib.Core.Refs.ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Action.core_ghost_ref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.core_ghost_ref (Tm_type U_zero))
  :named typing_PulseCore.Action.core_ghost_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Action.ghost_pts_to; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(314,4-314,16); use=PulseCore.Action.fsti(314,4-314,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
      (HasType @x2 (PulseCore.Action.ghost_ref @x0 @x1))
      (HasType @x3 @x0))
     (HasType (PulseCore.Action.ghost_pts_to @x0 @x1 @x2 @x3) PulseCore.InstantiatedSemantics.slprop))
    :pattern ((PulseCore.Action.ghost_pts_to @x0 @x1 @x2 @x3))
    :qid typing_PulseCore.Action.ghost_pts_to))
  :named typing_PulseCore.Action.ghost_pts_to))
; free var typing
;;; Fact-ids: Name PulseCore.Action.ghost_ref; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(313,4-313,13); use=PulseCore.Action.fsti(313,4-313,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0)))
     (HasType (PulseCore.Action.ghost_ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((PulseCore.Action.ghost_ref @x0 @x1))
    :qid typing_PulseCore.Action.ghost_ref))
  :named typing_PulseCore.Action.ghost_ref))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (r: Pulse.Lib.Core.Refs.ghost_pcm_ref p) (v: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Core.Refs.ghost_pcm_pts_to r v) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         PulseCore.InstantiatedSemantics.timeless (PulseCore.Action.ghost_pts_to r v) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_ghost_pcm_pts_to’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.Core.Refs.fsti(160,8-160,41); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
              (or
               label_2
               ;; def=Pulse.Lib.Core.Refs.fsti(160,8-160,41); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
               (Valid
                ;; def=Pulse.Lib.Core.Refs.fsti(160,8-160,41); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=PulseCore.Action.fsti(321,8-321,37); use=Pulse.Lib.Core.Refs.fst(82,59-82,80)
             (Valid
              ;; def=PulseCore.Action.fsti(321,8-321,37); use=Pulse.Lib.Core.Refs.fst(82,59-82,80)
              (PulseCore.InstantiatedSemantics.timeless
               (PulseCore.Action.ghost_pts_to @x0 @x1 @x2 @x3))))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.Refs.fst(82,42-82,90)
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

; QUERY ID: (Pulse.Lib.Core.Refs.timeless_ghost_pcm_pts_to, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
















; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.Core.Refs.ghost_pcm_ref p)
;   (x: FStar.Ghost.erased a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (v: FStar.Ghost.erased (v: a{FStar.PCM.compatible p x v /\ p.refine v})).
;   (* - Could not prove post-condition *)
;   forall (any_result: v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;     v == any_result ==> FStar.PCM.compatible p x v /\ p.refine v ==> FStar.PCM.compatible p x v
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.Lib.Core.Refs.ghost_read’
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
   ;; def=Pulse.Lib.Core.Refs.fsti(184,0-195,39); use=Pulse.Lib.Core.Refs.fsti(184,0-195,39)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_ghost_arrow_0b3d0bf594cb081d900fc62a88a9cdc5 @x0 @x1 @x3))
       (HasType
        @x5
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ U_zero)))
         (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.Refs.fsti(195,14-195,38)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3))
          ;; def=Pulse.Lib.Core.Refs.fsti(189,8-195,10); use=Pulse.Lib.Core.Refs.fsti(195,34-195,37)
          (=
           (FStar.Ghost.reveal
            (U_succ (U_succ (U_succ U_zero)))
            (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
            @x5)
           @x6)
          ;; def=Pulse.Lib.Core.Refs.fsti(192,25-192,41); use=Pulse.Lib.Core.Refs.fsti(195,36-195,37)
          (Valid
           ;; def=Pulse.Lib.Core.Refs.fsti(192,25-192,41); use=Pulse.Lib.Core.Refs.fsti(195,36-195,37)
           (FStar.PCM.compatible
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ U_zero)))
             (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
             @x5)))
          ;; def=Pulse.Lib.Core.Refs.fsti(192,45-192,55); use=Pulse.Lib.Core.Refs.fsti(195,36-195,37)
          (Valid
           ;; def=Pulse.Lib.Core.Refs.fsti(192,45-192,55); use=Pulse.Lib.Core.Refs.fsti(195,36-195,37)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
              @x0)
             @x1)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ U_zero)))
             (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
             @x5))))
         ;; def=Pulse.Lib.Core.Refs.fsti(189,12-189,28); use=Pulse.Lib.Core.Refs.fsti(195,36-195,37)
         (or
          label_1
          ;; def=Pulse.Lib.Core.Refs.fsti(189,12-189,28); use=Pulse.Lib.Core.Refs.fsti(195,36-195,37)
          (Valid
           ;; def=Pulse.Lib.Core.Refs.fsti(189,12-189,28); use=Pulse.Lib.Core.Refs.fsti(195,36-195,37)
           (FStar.PCM.compatible
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ U_zero)))
             (Tm_refine_b3be515311eee7f08aff94811f4ec7b1 @x0 @x1 @x3)
             @x5)))))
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

; QUERY ID: (Pulse.Lib.Core.Refs.ghost_read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: Pulse.Lib.Core.Refs.ghost_pcm_ref pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a {FStar.PCM.composable pcm v0 v1})
;   (any_result: a).
;   v0 == any_result ==> (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.Lib.Core.Refs.ghost_share’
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
   ;; def=Pulse.Lib.Core.Refs.fsti(208,0-217,61); use=Pulse.Lib.Core.Refs.fsti(208,0-217,61)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (Tm_refine_12f36f9cb6f99d9bceae705f6fc62a1b @x0 @x1 @x3))
       (HasType @x5 @x0)
       ;; def=FStar.PCM.fst(85,33-85,34); use=Pulse.Lib.Core.Refs.fsti(209,8-217,61)
       (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x5))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.Refs.fsti(209,8-217,61)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,38-85,61); use=Pulse.Lib.Core.Refs.fsti(216,29-216,39)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x6))
         ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(216,37-216,39)
         (or
          label_1
          ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(216,37-216,39)
          (Valid
           ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(216,37-216,39)
           (FStar.PCM.composable
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (Pulse.Lib.Core.Refs.ghost_share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: Pulse.Lib.Core.Refs.ghost_pcm_ref pcm)
;   (v0: FStar.Ghost.erased a)
;   (v1: FStar.Ghost.erased a)
;   (_: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     v0 == any_result ==>
;     (forall (any_result: a). v1 == any_result ==> FStar.PCM.composable pcm v0 v1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.Lib.Core.Refs.ghost_gather’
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
   ;; def=Pulse.Lib.Core.Refs.fsti(220,0-229,48); use=Pulse.Lib.Core.Refs.fsti(220,0-229,48)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x4 (FStar.Ghost.erased (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType
        @x5
        (Prims.squash
         (FStar.PCM.composable
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          @x1
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.Refs.fsti(229,14-229,47)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,33-85,34); use=Pulse.Lib.Core.Refs.fsti(229,14-229,47)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3) @x6))
         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.Refs.fsti(229,14-229,47)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x0)
             ;; def=FStar.PCM.fst(85,38-85,61); use=Pulse.Lib.Core.Refs.fsti(229,34-229,46)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4) @x7))
            ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(229,44-229,46)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(229,44-229,46)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(229,44-229,46)
              (FStar.PCM.composable
               (U_succ (U_succ (U_succ U_zero)))
               @x0
               @x1
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x3)
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ U_zero))) @x0 @x4)))))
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

; QUERY ID: (Pulse.Lib.Core.Refs.ghost_gather, 1)
; STATUS: unsat
