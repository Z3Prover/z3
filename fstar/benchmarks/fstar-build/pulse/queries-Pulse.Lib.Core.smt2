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
(declare-fun Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_404853dcb488496ddc71066f94b34500 (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_6b72b074ebb42377758d0062d672419a (Term) Term)
(declare-fun Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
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
(declare-fun PulseCore.IndirectionTheorySep.pure (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop () Term)
(declare-fun PulseCore.IndirectionTheorySep.star (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem_of (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics._eq () Term)
(declare-fun PulseCore.InstantiatedSemantics.emp (Dummy_sort) Term)
(declare-fun PulseCore.InstantiatedSemantics.laws (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.pure (Term) Term)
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
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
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
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 (Term) Term)
(declare-fun Tm_refine_bf59097bad3926d435ba6fbc6b23dd50 () Term)
(declare-fun Tm_refine_bfee3778b686fcf14598957384df16da (Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Equation for Pulse.Lib.Core.pure
;;; Fact-ids: Name Pulse.Lib.Core.pure; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(42,4-42,8); use=Pulse.Lib.Core.fst(42,4-42,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.pure @x0) (PulseCore.InstantiatedSemantics.pure @x0))
    :pattern ((Pulse.Lib.Core.pure @x0))
    :qid equation_Pulse.Lib.Core.pure))
  :named equation_Pulse.Lib.Core.pure))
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
; Equation for PulseCore.InstantiatedSemantics.pure
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.pure; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(49,4-49,8); use=PulseCore.InstantiatedSemantics.fst(49,4-49,8)
  (forall ((@x0 Term))
   (! (= (PulseCore.InstantiatedSemantics.pure @x0) (PulseCore.IndirectionTheorySep.pure @x0))
    :pattern ((PulseCore.InstantiatedSemantics.pure @x0))
    :qid equation_PulseCore.InstantiatedSemantics.pure))
  :named equation_PulseCore.InstantiatedSemantics.pure))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(40,4-40,7); use=Pulse.Lib.Core.fst(40,4-40,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.pure; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(42,4-42,8); use=Pulse.Lib.Core.fst(42,4-42,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Pulse.Lib.Core.pure @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.pure @x0))
    :qid typing_Pulse.Lib.Core.pure))
  :named typing_Pulse.Lib.Core.pure))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.pure; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(59,4-59,8); use=PulseCore.IndirectionTheorySep.fsti(59,4-59,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     (HasType (PulseCore.IndirectionTheorySep.pure @x0) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.pure @x0))
    :qid typing_PulseCore.IndirectionTheorySep.pure))
  :named typing_PulseCore.IndirectionTheorySep.pure))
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
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.pure; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(49,4-49,8); use=PulseCore.InstantiatedSemantics.fst(49,4-49,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     (HasType (PulseCore.InstantiatedSemantics.pure @x0) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.pure @x0))
    :qid typing_PulseCore.InstantiatedSemantics.pure))
  :named typing_PulseCore.InstantiatedSemantics.pure))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.prop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure p) ==> p pure_result) ==>
;     (forall (b:
;         Prims.squash (PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.pure p
;               )))
;         (any_result:
;         Prims.squash (PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.pure p
;               ))).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_pure’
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
      (HasType @x0 Prims.prop)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(43,22-43,41)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fst(43,22-43,41)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fst(43,22-43,41)
               (Valid
                ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fst(43,22-43,41)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(43,22-43,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(43,22-43,41)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(43,22-43,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(43,22-43,41)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(43,22-43,41)
         (forall ((@x2 Term))
          (! (implies
            (HasType
             @x2
             (Prims.squash
              (PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.pure @x0))))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(43,22-43,41)
            (forall ((@x3 Term))
             (! (implies
               (HasType
                @x3
                (Prims.squash
                 (PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.pure @x0))))
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(43,22-43,41)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(43,22-43,41)
                (ApplyTT @x1 @x3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.timeless_pure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.op_Star_Star (Term Term) Term)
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     Pulse.Lib.Core.timeless p /\ Pulse.Lib.Core.timeless q /\
;     (forall (pure_result: Prims.unit). Pulse.Lib.Core.timeless (p ** q) ==> p pure_result) ==>
;     PulseCore.IndirectionTheorySep.timeless p /\ PulseCore.IndirectionTheorySep.timeless q /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.star p q) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_star’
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
      (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fst(45,24-45,45)
          (Valid
           ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fst(45,24-45,45)
           (Pulse.Lib.Core.timeless @x0))
          ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fst(45,24-45,45)
          (Valid
           ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fst(45,24-45,45)
           (Pulse.Lib.Core.timeless @x1))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(45,24-45,45)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fst(45,24-45,45)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fst(45,24-45,45)
               (Valid
                ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fst(45,24-45,45)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(45,24-45,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(45,24-45,45)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(45,24-45,45)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(45,24-45,45)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Core.fst(45,24-45,45)
         (and
          ;; def=PulseCore.IndirectionTheorySep.fsti(209,40-209,50); use=Pulse.Lib.Core.fst(45,28-45,41)
          (or
           label_3
           ;; def=PulseCore.IndirectionTheorySep.fsti(209,40-209,50); use=Pulse.Lib.Core.fst(45,28-45,41)
           (Valid
            ;; def=PulseCore.IndirectionTheorySep.fsti(209,40-209,50); use=Pulse.Lib.Core.fst(45,28-45,41)
            (PulseCore.IndirectionTheorySep.timeless @x0)))
          ;; def=PulseCore.IndirectionTheorySep.fsti(209,54-209,64); use=Pulse.Lib.Core.fst(45,28-45,41)
          (or
           label_4
           ;; def=PulseCore.IndirectionTheorySep.fsti(209,54-209,64); use=Pulse.Lib.Core.fst(45,28-45,41)
           (Valid
            ;; def=PulseCore.IndirectionTheorySep.fsti(209,54-209,64); use=Pulse.Lib.Core.fst(45,28-45,41)
            (PulseCore.IndirectionTheorySep.timeless @x1)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(45,24-45,45)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=PulseCore.IndirectionTheorySep.fsti(209,75-209,94); use=Pulse.Lib.Core.fst(45,28-45,41)
              (Valid
               ;; def=PulseCore.IndirectionTheorySep.fsti(209,75-209,94); use=Pulse.Lib.Core.fst(45,28-45,41)
               (PulseCore.IndirectionTheorySep.timeless
                (PulseCore.IndirectionTheorySep.star @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(45,24-45,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(45,24-45,45)
              (ApplyTT @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.Core.timeless_star, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.op_exists_Star (Universe Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.op_exists_Star (Universe Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop_equiv (Term Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_0ff803b12bf53940e2413dcdda880c9b (Universe Term Term Term) Term)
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
; Equation for Pulse.Lib.Core.op_exists_Star
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(46,4-46,18); use=Pulse.Lib.Core.fst(46,4-46,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2)
     (PulseCore.InstantiatedSemantics.op_exists_Star @u0 @x1 @x2))
    :pattern ((Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))
    :qid equation_Pulse.Lib.Core.op_exists_Star))
  :named equation_Pulse.Lib.Core.op_exists_Star))
; Equation for PulseCore.InstantiatedSemantics.op_exists_Star
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.op_exists_Star; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(51,4-51,18); use=PulseCore.InstantiatedSemantics.fst(51,4-51,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.op_exists_Star @u0 @x1 @x2)
     (PulseCore.IndirectionTheorySep.op_exists_Star @u0 @x1 @x2))
    :pattern ((PulseCore.InstantiatedSemantics.op_exists_Star @u0 @x1 @x2))
    :qid equation_PulseCore.InstantiatedSemantics.op_exists_Star))
  :named equation_PulseCore.InstantiatedSemantics.op_exists_Star))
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
; haseq for Tm_refine_0ff803b12bf53940e2413dcdda880c9b
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_equiv_exists; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(71,14-71,50); use=PulseCore.InstantiatedSemantics.fst(74,4-74,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ff803b12bf53940e2413dcdda880c9b @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0ff803b12bf53940e2413dcdda880c9b @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0ff803b12bf53940e2413dcdda880c9b))
  :named haseqTm_refine_0ff803b12bf53940e2413dcdda880c9b))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_equiv_exists; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(71,14-71,50); use=PulseCore.InstantiatedSemantics.fst(74,4-74,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ff803b12bf53940e2413dcdda880c9b @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.InstantiatedSemantics.fsti(71,14-71,50); use=PulseCore.InstantiatedSemantics.fst(74,4-74,23)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=PulseCore.InstantiatedSemantics.fsti(71,25-71,49); use=PulseCore.InstantiatedSemantics.fst(74,4-74,23)
         (Valid
          ;; def=PulseCore.InstantiatedSemantics.fsti(71,25-71,49); use=PulseCore.InstantiatedSemantics.fst(74,4-74,23)
          (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x4 @x6) (ApplyTT @x5 @x6))))
        :qid refinement_interpretation_Tm_refine_0ff803b12bf53940e2413dcdda880c9b.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ff803b12bf53940e2413dcdda880c9b @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0ff803b12bf53940e2413dcdda880c9b))
  :named refinement_interpretation_Tm_refine_0ff803b12bf53940e2413dcdda880c9b))
; refinement kinding
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_equiv_exists; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(71,14-71,50); use=PulseCore.InstantiatedSemantics.fst(74,4-74,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0ff803b12bf53940e2413dcdda880c9b @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0ff803b12bf53940e2413dcdda880c9b @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ff803b12bf53940e2413dcdda880c9b))
  :named refinement_kinding_Tm_refine_0ff803b12bf53940e2413dcdda880c9b))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(46,4-46,18); use=Pulse.Lib.Core.fst(46,4-46,18)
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.op_exists_Star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(61,6-61,13); use=PulseCore.IndirectionTheorySep.fsti(61,6-61,13)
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
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.op_exists_Star; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(51,4-51,18); use=PulseCore.InstantiatedSemantics.fst(51,4-51,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u0)))
     (HasType
      (PulseCore.InstantiatedSemantics.op_exists_Star @u0 @x1 @x2)
      PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.op_exists_Star @u0 @x1 @x2))
    :qid typing_PulseCore.InstantiatedSemantics.op_exists_Star))
  :named typing_PulseCore.InstantiatedSemantics.op_exists_Star))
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
; universe local constant
(declare-fun a () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_5a4c84b068b05658cae61d4fd4227141 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(48,12-48,34); use=Pulse.Lib.Core.fst(48,12-48,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5a4c84b068b05658cae61d4fd4227141 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a4c84b068b05658cae61d4fd4227141 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a4c84b068b05658cae61d4fd4227141))
  :named refinement_kinding_Tm_refine_5a4c84b068b05658cae61d4fd4227141))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(48,12-48,34); use=Pulse.Lib.Core.fst(48,12-48,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a4c84b068b05658cae61d4fd4227141 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fst(48,12-48,34); use=Pulse.Lib.Core.fst(48,12-48,34)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=Pulse.Lib.Core.fst(48,23-48,33); use=Pulse.Lib.Core.fst(48,23-48,33)
         (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
        :qid refinement_interpretation_Tm_refine_5a4c84b068b05658cae61d4fd4227141.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a4c84b068b05658cae61d4fd4227141 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5a4c84b068b05658cae61d4fd4227141))
  :named refinement_interpretation_Tm_refine_5a4c84b068b05658cae61d4fd4227141))
; haseq for Tm_refine_5a4c84b068b05658cae61d4fd4227141
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(48,12-48,34); use=Pulse.Lib.Core.fst(48,12-48,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a4c84b068b05658cae61d4fd4227141 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5a4c84b068b05658cae61d4fd4227141 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5a4c84b068b05658cae61d4fd4227141))
  :named haseqTm_refine_5a4c84b068b05658cae61d4fd4227141))
; x: a -> squash (I.slprop_equiv (p x) (q x))
(declare-fun Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4 (Term Term Term Universe) Term)
; kinding_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(47,25-47,26); use=Pulse.Lib.Core.fst(47,43-54,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4))
  :named kinding_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(47,25-47,26); use=Pulse.Lib.Core.fst(47,43-54,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4 @x2 @x3 @x4 @u5)))
    :qid Pulse.Lib.Core_pre_typing_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4))
  :named Pulse.Lib.Core_pre_typing_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4))
; interpretation_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(47,25-47,26); use=Pulse.Lib.Core.fst(47,43-54,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4 @x1 @x2 @x3 @u4))
     (and
      ;; def=Pulse.Lib.Core.fst(47,25-47,26); use=Pulse.Lib.Core.fst(47,43-54,32)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType
          (ApplyTT @x0 @x5)
          (Prims.squash
           (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x2 @x5) (ApplyTT @x3 @x5)))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4 @x1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4))


; Encoding query formula : forall (a: Type)
;   (p: (_: a -> Pulse.Lib.Core.slprop))
;   (q: (_: a -> Pulse.Lib.Core.slprop))
;   (_: Prims.squash (forall (x: a). p x == q x)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (exists . p) == (exists . q) ==> p pure_result) ==>
;     (forall (x: a).
;         (* - Could not prove post-condition *)
;         forall (b: Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (p x) (p x))).
;           PulseCore.InstantiatedSemantics.slprop_equiv (p x) (p x) ==>
;           PulseCore.InstantiatedSemantics.slprop_equiv (p x) (q x)) /\
;     (forall (any_result:
;         (x: a -> Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (p x) (q x))))
;         (any_result:
;         Prims.squash (forall (x: a). PulseCore.InstantiatedSemantics.slprop_equiv (p x) (q x)))
;         (any_result:
;         Prims.squash (forall (x: a). PulseCore.InstantiatedSemantics.slprop_equiv (p x) (q x))).
;         (forall (x: a). PulseCore.InstantiatedSemantics.slprop_equiv (p x) (q x)) /\
;         (forall (any_result: Prims.unit)
;             (any_result:
;             Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (exists . p) (exists . q)))
;             (any_result:
;             Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (exists . p) (exists . q))).
;             p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exists_extensional’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x3 (Tm_refine_5a4c84b068b05658cae61d4fd4227141 a @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(50,4-54,32)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.Core.fst(49,10-49,48); use=Pulse.Lib.Core.fst(50,4-54,32)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fst(49,10-49,48); use=Pulse.Lib.Core.fst(50,4-54,32)
               (=
                (Pulse.Lib.Core.op_exists_Star a @x0 @x1)
                (Pulse.Lib.Core.op_exists_Star a @x0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(50,4-54,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(50,4-54,32)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(50,4-54,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(50,4-54,32)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(50,4-54,32)
         (and
          ;; def=Pulse.Lib.Core.fst(50,4-54,32); use=Pulse.Lib.Core.fst(50,4-54,32)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 @x0)
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(51,9-53,5)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType
                  @x6
                  (Prims.squash
                   (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x1 @x5) (ApplyTT @x1 @x5))))
                 ;; def=PulseCore.InstantiatedSemantics.fsti(54,2-54,18); use=Pulse.Lib.Core.fst(52,8-52,25)
                 (Valid
                  ;; def=PulseCore.InstantiatedSemantics.fsti(54,2-54,18); use=Pulse.Lib.Core.fst(52,8-52,25)
                  (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x1 @x5) (ApplyTT @x1 @x5))))
                ;; def=Pulse.Lib.Core.fst(50,24-50,48); use=Pulse.Lib.Core.fst(51,9-53,5)
                (or
                 label_3
                 ;; def=Pulse.Lib.Core.fst(50,24-50,48); use=Pulse.Lib.Core.fst(51,9-53,5)
                 (Valid
                  ;; def=Pulse.Lib.Core.fst(50,24-50,48); use=Pulse.Lib.Core.fst(51,9-53,5)
                  (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x1 @x5) (ApplyTT @x2 @x5)))))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(50,4-54,32)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_arrow_d28819fa3732cc43a7c6c24c2b9596a4 @x0 @x1 @x2 a))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(50,4-54,32)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 (Tm_refine_0ff803b12bf53940e2413dcdda880c9b a @x0 @x1 @x2))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(50,4-54,32)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType @x7 (Tm_refine_0ff803b12bf53940e2413dcdda880c9b a @x0 @x1 @x2))
                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(50,4-54,32)
                   (and
                    ;; def=PulseCore.InstantiatedSemantics.fsti(71,14-71,50); use=Pulse.Lib.Core.fst(54,30-54,32)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 @x0)
                       ;; def=PulseCore.InstantiatedSemantics.fsti(71,25-71,49); use=Pulse.Lib.Core.fst(54,30-54,32)
                       (or
                        label_4
                        ;; def=PulseCore.InstantiatedSemantics.fsti(71,25-71,49); use=Pulse.Lib.Core.fst(54,30-54,32)
                        (Valid
                         ;; def=PulseCore.InstantiatedSemantics.fsti(71,25-71,49); use=Pulse.Lib.Core.fst(54,30-54,32)
                         (PulseCore.InstantiatedSemantics.slprop_equiv
                          (ApplyTT @x1 @x8)
                          (ApplyTT @x2 @x8)))))
                      :qid @query.8))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(50,4-54,32)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 Prims.unit)
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(50,4-54,32)
                       (forall ((@x9 Term))
                        (! (implies
                          (HasType
                           @x9
                           (Prims.squash
                            (PulseCore.InstantiatedSemantics.slprop_equiv
                             (PulseCore.InstantiatedSemantics.op_exists_Star a @x0 @x1)
                             (PulseCore.InstantiatedSemantics.op_exists_Star a @x0 @x2))))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(50,4-54,32)
                          (forall ((@x10 Term))
                           (! (implies
                             (HasType
                              @x10
                              (Prims.squash
                               (PulseCore.InstantiatedSemantics.slprop_equiv
                                (PulseCore.InstantiatedSemantics.op_exists_Star a @x0 @x1)
                                (PulseCore.InstantiatedSemantics.op_exists_Star a @x0 @x2))))
                             ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(50,4-54,32)
                             (Valid
                              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(50,4-54,32)
                              (ApplyTT @x4 @x10)))
                            :qid @query.11)))
                         :qid @query.10)))
                      :qid @query.9))))
                  :qid @query.7)))
               :qid @query.6)))
            :qid @query.5))))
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

; QUERY ID: (Pulse.Lib.Core.exists_extensional, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_abs_7358bb1256b6e64970c6650590cbe31b (Term Universe Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; interpretation_Tm_abs_7358bb1256b6e64970c6650590cbe31b
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_exists; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(211,28-211,31); use=PulseCore.IndirectionTheorySep.fsti(211,28-211,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x1 @u2 @x3) @x0) (ApplyTT @x3 @x0))
    :pattern ((ApplyTT (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_7358bb1256b6e64970c6650590cbe31b))
  :named interpretation_Tm_abs_7358bb1256b6e64970c6650590cbe31b))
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
; typing_Tm_abs_7358bb1256b6e64970c6650590cbe31b
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_exists; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(211,28-211,31); use=PulseCore.IndirectionTheorySep.fsti(211,28-211,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 @u1 @x2)
     (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 @u1))
    :pattern ((Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 @u1 @x2))
    :qid typing_Tm_abs_7358bb1256b6e64970c6650590cbe31b))
  :named typing_Tm_abs_7358bb1256b6e64970c6650590cbe31b))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





(declare-fun Tm_abs_25c2722fb7d0796d73767f0e9122061a (Term Universe Term) Term)
; typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(59,49-59,52); use=Pulse.Lib.Core.fst(59,49-59,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 @u1 @x2)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 @u1 @x2))
    :qid typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
  :named typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
; interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(59,49-59,52); use=Pulse.Lib.Core.fst(59,49-59,52)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x1 @u2 @x3) @x0) (ApplyTT @x3 @x0))
    :pattern ((ApplyTT (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
  :named interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a))




; Encoding query formula : forall (a: Type) (p: (_: a -> Pulse.Lib.Core.slprop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: a). Pulse.Lib.Core.timeless (p x)) /\
;     (forall (pure_result: Prims.unit). Pulse.Lib.Core.timeless (exists . p) ==> p pure_result) ==>
;     (forall (b: Prims.squash Prims.l_True) (pure_result: Prims.unit).
;         (exists . p) == (exists* (x: a). p x) ==>
;         (forall (x: a). PulseCore.IndirectionTheorySep.timeless (p x)) /\
;         (forall (pure_result: Prims.unit).
;             PulseCore.IndirectionTheorySep.timeless (exists* (x: a). p x) ==>
;             PulseCore.IndirectionTheorySep.timeless (exists* (x: a). p x) /\
;             (forall (any_result: Prims.unit)
;                 (b: Prims.squash (PulseCore.IndirectionTheorySep.timeless (exists* (x: a). p x)))
;                 (any_result: Prims.unit).
;                 p any_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_exists’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.Core.fsti(99,14-99,38); use=Pulse.Lib.Core.fst(56,2-60,4)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 @x0)
             ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fst(56,2-60,4)
             (Valid
              ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fst(56,2-60,4)
              (Pulse.Lib.Core.timeless (ApplyTT @x1 @x3))))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(56,2-60,4)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fst(56,2-60,4)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fst(56,2-60,4)
               (Valid
                ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fst(56,2-60,4)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star a @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(56,2-60,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(56,2-60,4)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(56,2-60,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(56,2-60,4)
               (ApplyTT @x2 @x3)))
            :qid @query.3)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(56,2-60,4)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(56,2-56,20)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Prims.unit)
                ;; def=Pulse.Lib.Core.fst(49,10-49,48); use=Pulse.Lib.Core.fst(56,2-56,20)
                (=
                 (Pulse.Lib.Core.op_exists_Star a @x0 @x1)
                 (Pulse.Lib.Core.op_exists_Star
                  a
                  @x0
                  (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 a @x1))))
               ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Core.fst(57,6-57,21)
               (and
                ;; def=PulseCore.IndirectionTheorySep.fsti(213,64-213,88); use=Pulse.Lib.Core.fst(57,6-57,21)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 @x0)
                   ;; def=PulseCore.IndirectionTheorySep.fsti(213,74-213,88); use=Pulse.Lib.Core.fst(57,6-57,21)
                   (or
                    label_3
                    ;; def=PulseCore.IndirectionTheorySep.fsti(213,74-213,88); use=Pulse.Lib.Core.fst(57,6-57,21)
                    (Valid
                     ;; def=PulseCore.IndirectionTheorySep.fsti(213,74-213,88); use=Pulse.Lib.Core.fst(57,6-57,21)
                     (PulseCore.IndirectionTheorySep.timeless (ApplyTT @x1 @x5)))))
                  :qid @query.6))
                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(57,6-57,21)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.unit)
                    ;; def=PulseCore.IndirectionTheorySep.fsti(213,99-213,124); use=Pulse.Lib.Core.fst(57,6-57,21)
                    (Valid
                     ;; def=PulseCore.IndirectionTheorySep.fsti(213,99-213,124); use=Pulse.Lib.Core.fst(57,6-57,21)
                     (PulseCore.IndirectionTheorySep.timeless
                      (PulseCore.IndirectionTheorySep.op_exists_Star
                       a
                       @x0
                       (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 a @x1)))))
                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(56,2-60,4)
                   (and
                    ;; def=Pulse.Lib.Core.fst(58,23-58,58); use=Pulse.Lib.Core.fst(58,61-58,63)
                    (or
                     label_4
                     ;; def=Pulse.Lib.Core.fst(58,23-58,58); use=Pulse.Lib.Core.fst(58,61-58,63)
                     (Valid
                      ;; def=Pulse.Lib.Core.fst(58,23-58,58); use=Pulse.Lib.Core.fst(58,61-58,63)
                      (PulseCore.IndirectionTheorySep.timeless
                       (PulseCore.IndirectionTheorySep.op_exists_Star
                        a
                        @x0
                        (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 a @x1)))))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(56,2-60,4)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 Prims.unit)
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(56,2-60,4)
                       (forall ((@x7 Term))
                        (! (implies
                          (HasType
                           @x7
                           (Prims.squash
                            (PulseCore.IndirectionTheorySep.timeless
                             (Pulse.Lib.Core.op_exists_Star
                              a
                              @x0
                              (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 a @x1)))))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(56,2-60,4)
                          (forall ((@x8 Term))
                           (! (implies
                             (HasType @x8 Prims.unit)
                             ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(56,2-60,4)
                             (Valid
                              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(56,2-60,4)
                              (ApplyTT @x2 @x8)))
                            :qid @query.10)))
                         :qid @query.9)))
                      :qid @query.8))))
                  :qid @query.7))))
              :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.timeless_exists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.slprop_equiv (Term Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (pf: Prims.squash (Pulse.Lib.Core.slprop_equiv p q)).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (PulseCore.InstantiatedSemantics.slprop_equiv p q <==> p == q) ==> p == q
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_slprop_equiv’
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
      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(62,33-62,50)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.unit)
          ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(62,33-62,50)
          (iff
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(62,33-62,50)
           (Valid
            ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(62,33-62,50)
            (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(62,33-62,50)
           (= @x0 @x1)))
         ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fst(62,33-62,54)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fst(62,33-62,54)
          (= @x0 @x1)))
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

; QUERY ID: (Pulse.Lib.Core.elim_slprop_equiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.slprop_post_equiv (Universe Term Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop_post_equiv (Universe Term Term Term) Term)
(declare-fun Tm_abs_7aa10f93113c1b84a68c37a69c020daf (Term Universe Term Term) Term)
; Equation for PulseCore.InstantiatedSemantics.slprop_post_equiv
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(96,4-96,21); use=PulseCore.InstantiatedSemantics.fsti(96,4-96,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u0 @x2 @x3)))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
    :qid defn_equation_PulseCore.InstantiatedSemantics.slprop_post_equiv))
  :named defn_equation_PulseCore.InstantiatedSemantics.slprop_post_equiv))
; Equation for Pulse.Lib.Core.slprop_post_equiv
;;; Fact-ids: Name Pulse.Lib.Core.slprop_post_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(63,4-63,21); use=Pulse.Lib.Core.fst(63,4-63,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Core.slprop_post_equiv @u0 @x1 @x2 @x3)
     (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.slprop_post_equiv @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.slprop_post_equiv))
  :named equation_Pulse.Lib.Core.slprop_post_equiv))
; Equation for PulseCore.InstantiatedSemantics.slprop_post_equiv
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(96,4-96,21); use=PulseCore.InstantiatedSemantics.fsti(96,4-96,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
     ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=PulseCore.InstantiatedSemantics.fsti(98,12-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,12-98,36)
        (Valid
         ;; def=PulseCore.InstantiatedSemantics.fsti(98,12-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,12-98,36)
         (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x2 @x4) (ApplyTT @x3 @x4))))
       :qid equation_PulseCore.InstantiatedSemantics.slprop_post_equiv.1)))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.InstantiatedSemantics.slprop_post_equiv))
  :named equation_PulseCore.InstantiatedSemantics.slprop_post_equiv))
; interpretation_Tm_abs_7aa10f93113c1b84a68c37a69c020daf
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u2 @x3 @x4) @x0)
     (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_7aa10f93113c1b84a68c37a69c020daf))
  :named interpretation_Tm_abs_7aa10f93113c1b84a68c37a69c020daf))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u0 @x2 @x3)))
     ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=PulseCore.InstantiatedSemantics.fsti(98,12-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,12-98,36)
        (Valid
         ;; def=PulseCore.InstantiatedSemantics.fsti(98,12-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,12-98,36)
         (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x2 @x4) (ApplyTT @x3 @x4))))
       :qid l_quant_interp_a91f8eca7beb8ab42fdd4028904ee7b2.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_a91f8eca7beb8ab42fdd4028904ee7b2))
  :named l_quant_interp_a91f8eca7beb8ab42fdd4028904ee7b2))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop_post_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(63,4-63,21); use=Pulse.Lib.Core.fst(63,4-63,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0))
      (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType (Pulse.Lib.Core.slprop_post_equiv @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Pulse.Lib.Core.slprop_post_equiv @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.slprop_post_equiv))
  :named typing_Pulse.Lib.Core.slprop_post_equiv))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(96,4-96,21); use=PulseCore.InstantiatedSemantics.fsti(96,4-96,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u0))
      (HasType @x3 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u0)))
     (HasType (PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.InstantiatedSemantics.slprop_post_equiv @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.InstantiatedSemantics.slprop_post_equiv))
  :named typing_PulseCore.InstantiatedSemantics.slprop_post_equiv))
; typing_Tm_abs_7aa10f93113c1b84a68c37a69c020daf
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop_post_equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(98,2-98,36); use=PulseCore.InstantiatedSemantics.fsti(98,2-98,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_7aa10f93113c1b84a68c37a69c020daf @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_7aa10f93113c1b84a68c37a69c020daf))
  :named typing_Tm_abs_7aa10f93113c1b84a68c37a69c020daf))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (t: Type)
;   (p: (_: t -> Pulse.Lib.Core.slprop))
;   (q: (_: t -> Pulse.Lib.Core.slprop))
;   (pf: Prims.squash (Pulse.Lib.Core.slprop_post_equiv p q))
;   (x: t).
;   (* - Could not prove post-condition *) forall (x: t). Pulse.Lib.Core.slprop_equiv (p x) (q x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_slprop_post_equiv’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x3 (Prims.squash (Pulse.Lib.Core.slprop_post_equiv a @x0 @x1 @x2)))
       (HasType @x4 @x0))
      ;; def=FStar.Classical.Sugar.fsti(58,17-58,36); use=Pulse.Lib.Core.fst(78,19-78,46)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x0)
         ;; def=Pulse.Lib.Core.fst(78,22-78,46); use=Pulse.Lib.Core.fst(78,22-78,46)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fst(78,22-78,46); use=Pulse.Lib.Core.fst(78,22-78,46)
          (Valid
           ;; def=Pulse.Lib.Core.fst(78,22-78,46); use=Pulse.Lib.Core.fst(78,22-78,46)
           (Pulse.Lib.Core.slprop_equiv (ApplyTT @x1 @x5) (ApplyTT @x2 @x5)))))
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

; QUERY ID: (Pulse.Lib.Core.elim_slprop_post_equiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v0: Pulse.Lib.Core.slprop)
;   (v1: Pulse.Lib.Core.slprop)
;   (p: Prims.squash (Pulse.Lib.Core.slprop_equiv v0 v1)).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (PulseCore.InstantiatedSemantics.slprop_equiv v0 v1 <==> v0 == v1) ==>
;     Pulse.Lib.Core.slprop_equiv v0 v1 ==> Pulse.Lib.Core.slprop_equiv v1 v0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_equiv_sym’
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
      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(86,4-86,21)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.unit)
          ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(86,4-86,21)
          (iff
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(86,4-86,21)
           (Valid
            ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(86,4-86,21)
            (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(86,4-86,21)
           (= @x0 @x1))
          ;; def=Pulse.Lib.Core.fst(84,46-84,66); use=Pulse.Lib.Core.fst(86,29-86,30)
          (Valid
           ;; def=Pulse.Lib.Core.fst(84,46-84,66); use=Pulse.Lib.Core.fst(86,29-86,30)
           (Pulse.Lib.Core.slprop_equiv @x0 @x1)))
         ;; def=Pulse.Lib.Core.fst(85,4-85,22); use=Pulse.Lib.Core.fst(86,29-86,30)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fst(85,4-85,22); use=Pulse.Lib.Core.fst(86,29-86,30)
          (Valid
           ;; def=Pulse.Lib.Core.fst(85,4-85,22); use=Pulse.Lib.Core.fst(86,29-86,30)
           (Pulse.Lib.Core.slprop_equiv @x1 @x0))))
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

; QUERY ID: (Pulse.Lib.Core.slprop_equiv_sym, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v0: Pulse.Lib.Core.slprop)
;   (v1: Pulse.Lib.Core.slprop)
;   (v2: Pulse.Lib.Core.slprop)
;   (p: Prims.squash (Pulse.Lib.Core.slprop_equiv v0 v1))
;   (q: Prims.squash (Pulse.Lib.Core.slprop_equiv v1 v2)).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (PulseCore.InstantiatedSemantics.slprop_equiv v0 v1 <==> v0 == v1) ==>
;     (forall (pure_result: Prims.unit).
;         (PulseCore.InstantiatedSemantics.slprop_equiv v1 v2 <==> v1 == v2) ==>
;         Pulse.Lib.Core.slprop_equiv v0 v1 ==> Pulse.Lib.Core.slprop_equiv v0 v2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_equiv_trans’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x0 @x1)))
       (HasType @x4 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x1 @x2))))
      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(93,4-93,21)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Prims.unit)
          ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(93,4-93,21)
          (iff
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(93,4-93,21)
           (Valid
            ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(93,4-93,21)
            (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(93,4-93,21)
           (= @x0 @x1)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(94,4-94,21)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(94,4-94,21)
             (iff
              ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(94,4-94,21)
              (Valid
               ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(94,4-94,21)
               (PulseCore.InstantiatedSemantics.slprop_equiv @x1 @x2))
              ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(94,4-94,21)
              (= @x1 @x2))
             ;; def=Pulse.Lib.Core.fst(90,16-90,36); use=Pulse.Lib.Core.fst(95,4-95,5)
             (Valid
              ;; def=Pulse.Lib.Core.fst(90,16-90,36); use=Pulse.Lib.Core.fst(95,4-95,5)
              (Pulse.Lib.Core.slprop_equiv @x0 @x1)))
            ;; def=Pulse.Lib.Core.fst(92,4-92,22); use=Pulse.Lib.Core.fst(95,4-95,5)
            (or
             label_1
             ;; def=Pulse.Lib.Core.fst(92,4-92,22); use=Pulse.Lib.Core.fst(95,4-95,5)
             (Valid
              ;; def=Pulse.Lib.Core.fst(92,4-92,22); use=Pulse.Lib.Core.fst(95,4-95,5)
              (Pulse.Lib.Core.slprop_equiv @x0 @x2))))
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

; QUERY ID: (Pulse.Lib.Core.slprop_equiv_trans, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (p3: Pulse.Lib.Core.slprop).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (p1 ** p2 ** p3) (p1 ** p2 ** p3))).
;     PulseCore.InstantiatedSemantics.slprop_equiv (p1 ** p2 ** p3) (p1 ** p2 ** p3) ==>
;     Pulse.Lib.Core.slprop_equiv ((p1 ** p2) ** p3) (p1 ** p2 ** p3)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_equiv_assoc’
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
       (HasType @x2 Pulse.Lib.Core.slprop))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(107,4-107,31)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (Prims.squash
            (PulseCore.InstantiatedSemantics.slprop_equiv
             (PulseCore.InstantiatedSemantics.op_Star_Star
              @x0
              (PulseCore.InstantiatedSemantics.op_Star_Star @x1 @x2))
             (PulseCore.InstantiatedSemantics.op_Star_Star
              @x0
              (PulseCore.InstantiatedSemantics.op_Star_Star @x1 @x2)))))
          ;; def=PulseCore.InstantiatedSemantics.fsti(66,2-66,50); use=Pulse.Lib.Core.fst(107,4-107,22)
          (Valid
           ;; def=PulseCore.InstantiatedSemantics.fsti(66,2-66,50); use=Pulse.Lib.Core.fst(107,4-107,22)
           (PulseCore.InstantiatedSemantics.slprop_equiv
            (PulseCore.InstantiatedSemantics.op_Star_Star
             @x0
             (PulseCore.InstantiatedSemantics.op_Star_Star @x1 @x2))
            (PulseCore.InstantiatedSemantics.op_Star_Star
             @x0
             (PulseCore.InstantiatedSemantics.op_Star_Star @x1 @x2)))))
         ;; def=Pulse.Lib.Core.fst(106,4-106,54); use=Pulse.Lib.Core.fst(107,4-107,31)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fst(106,4-106,54); use=Pulse.Lib.Core.fst(107,4-107,31)
          (Valid
           ;; def=Pulse.Lib.Core.fst(106,4-106,54); use=Pulse.Lib.Core.fst(107,4-107,31)
           (Pulse.Lib.Core.slprop_equiv
            (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x0 @x1) @x2)
            (Pulse.Lib.Core.op_Star_Star @x0 (Pulse.Lib.Core.op_Star_Star @x1 @x2))))))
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

; QUERY ID: (Pulse.Lib.Core.slprop_equiv_assoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___59 () Universe)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_13a24da21e7cb69525871d1ff045dd16 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(110,14-110,50); use=Pulse.Lib.Core.fst(110,14-110,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_13a24da21e7cb69525871d1ff045dd16 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_13a24da21e7cb69525871d1ff045dd16 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_13a24da21e7cb69525871d1ff045dd16))
  :named refinement_kinding_Tm_refine_13a24da21e7cb69525871d1ff045dd16))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(110,14-110,50); use=Pulse.Lib.Core.fst(110,14-110,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_13a24da21e7cb69525871d1ff045dd16 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fst(110,14-110,50); use=Pulse.Lib.Core.fst(110,14-110,50)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=Pulse.Lib.Core.fst(110,25-110,49); use=Pulse.Lib.Core.fst(110,25-110,49)
         (Valid
          ;; def=Pulse.Lib.Core.fst(110,25-110,49); use=Pulse.Lib.Core.fst(110,25-110,49)
          (Pulse.Lib.Core.slprop_equiv (ApplyTT @x4 @x6) (ApplyTT @x5 @x6))))
        :qid refinement_interpretation_Tm_refine_13a24da21e7cb69525871d1ff045dd16.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_13a24da21e7cb69525871d1ff045dd16 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_13a24da21e7cb69525871d1ff045dd16))
  :named refinement_interpretation_Tm_refine_13a24da21e7cb69525871d1ff045dd16))
; haseq for Tm_refine_13a24da21e7cb69525871d1ff045dd16
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(110,14-110,50); use=Pulse.Lib.Core.fst(110,14-110,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_13a24da21e7cb69525871d1ff045dd16 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_13a24da21e7cb69525871d1ff045dd16 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_13a24da21e7cb69525871d1ff045dd16))
  :named haseqTm_refine_13a24da21e7cb69525871d1ff045dd16))
; Encoding query formula : forall (a: Type)
;   (p: (_: a -> Pulse.Lib.Core.slprop))
;   (q: (_: a -> Pulse.Lib.Core.slprop))
;   (_: Prims.squash (forall (x: a). Pulse.Lib.Core.slprop_equiv (p x) (q x))).
;   (* - Could not prove post-condition *)
;   forall (x: a). PulseCore.InstantiatedSemantics.slprop_equiv (p x) (q x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_equiv_exists’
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
       (HasType @x0 (Tm_type uu___59))
       (HasType @x1 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 uu___59))
       (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 uu___59))
       (HasType @x3 (Tm_refine_13a24da21e7cb69525871d1ff045dd16 uu___59 @x0 @x1 @x2)))
      ;; def=PulseCore.InstantiatedSemantics.fsti(71,14-71,50); use=Pulse.Lib.Core.fst(112,28-112,30)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x0)
         ;; def=PulseCore.InstantiatedSemantics.fsti(71,25-71,49); use=Pulse.Lib.Core.fst(112,28-112,30)
         (or
          label_1
          ;; def=PulseCore.InstantiatedSemantics.fsti(71,25-71,49); use=Pulse.Lib.Core.fst(112,28-112,30)
          (Valid
           ;; def=PulseCore.InstantiatedSemantics.fsti(71,25-71,49); use=Pulse.Lib.Core.fst(112,28-112,30)
           (PulseCore.InstantiatedSemantics.slprop_equiv (ApplyTT @x1 @x4) (ApplyTT @x2 @x4)))))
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

; QUERY ID: (Pulse.Lib.Core.slprop_equiv_exists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (p3: Pulse.Lib.Core.slprop)
;   (p4: Pulse.Lib.Core.slprop)
;   (f: Prims.squash (Pulse.Lib.Core.slprop_equiv p1 p3))
;   (g: Prims.squash (Pulse.Lib.Core.slprop_equiv p2 p4)).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (PulseCore.InstantiatedSemantics.slprop_equiv p1 p3 <==> p1 == p3) ==>
;     (forall (pure_result: Prims.unit).
;         (PulseCore.InstantiatedSemantics.slprop_equiv p2 p4 <==> p2 == p4) ==>
;         (forall (b: Prims.squash (Pulse.Lib.Core.slprop_equiv (p1 ** p2) (p1 ** p2))).
;             Pulse.Lib.Core.slprop_equiv (p1 ** p2) (p1 ** p2) ==>
;             Pulse.Lib.Core.slprop_equiv (p1 ** p2) (p3 ** p4)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_equiv_cong’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x0 @x2)))
       (HasType @x5 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x1 @x3))))
      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(118,4-118,21)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.unit)
          ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(118,4-118,21)
          (iff
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(118,4-118,21)
           (Valid
            ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(118,4-118,21)
            (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x2))
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(118,4-118,21)
           (= @x0 @x2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(119,4-119,21)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 Prims.unit)
             ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(119,4-119,21)
             (iff
              ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(119,4-119,21)
              (Valid
               ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(119,4-119,21)
               (PulseCore.InstantiatedSemantics.slprop_equiv @x1 @x3))
              ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(119,4-119,21)
              (= @x1 @x3)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(118,4-120,32)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType
                 @x8
                 (Prims.squash
                  (Pulse.Lib.Core.slprop_equiv
                   (Pulse.Lib.Core.op_Star_Star @x0 @x1)
                   (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
                ;; def=Pulse.Lib.Core.fsti(119,36-119,54); use=Pulse.Lib.Core.fst(120,4-120,21)
                (Valid
                 ;; def=Pulse.Lib.Core.fsti(119,36-119,54); use=Pulse.Lib.Core.fst(120,4-120,21)
                 (Pulse.Lib.Core.slprop_equiv
                  (Pulse.Lib.Core.op_Star_Star @x0 @x1)
                  (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
               ;; def=Pulse.Lib.Core.fst(117,4-117,38); use=Pulse.Lib.Core.fst(120,4-120,32)
               (or
                label_1
                ;; def=Pulse.Lib.Core.fst(117,4-117,38); use=Pulse.Lib.Core.fst(120,4-120,32)
                (Valid
                 ;; def=Pulse.Lib.Core.fst(117,4-117,38); use=Pulse.Lib.Core.fst(120,4-120,32)
                 (Pulse.Lib.Core.slprop_equiv
                  (Pulse.Lib.Core.op_Star_Star @x0 @x1)
                  (Pulse.Lib.Core.op_Star_Star @x2 @x3)))))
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

; QUERY ID: (Pulse.Lib.Core.slprop_equiv_cong, 1)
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
; While typechecking the top-level declaration ‘let slprop_equiv_ext’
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
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(122,31-122,51)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x0 @x0)))
          ;; def=Pulse.Lib.Core.fsti(119,36-119,54); use=Pulse.Lib.Core.fst(122,31-122,48)
          (Valid
           ;; def=Pulse.Lib.Core.fsti(119,36-119,54); use=Pulse.Lib.Core.fst(122,31-122,48)
           (Pulse.Lib.Core.slprop_equiv @x0 @x0)))
         ;; def=Pulse.Lib.Core.fsti(145,4-145,22); use=Pulse.Lib.Core.fst(122,31-122,51)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fsti(145,4-145,22); use=Pulse.Lib.Core.fst(122,31-122,51)
          (Valid
           ;; def=Pulse.Lib.Core.fsti(145,4-145,22); use=Pulse.Lib.Core.fst(122,31-122,51)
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

; QUERY ID: (Pulse.Lib.Core.slprop_equiv_ext, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_129a0e1764bdad0cb82b052e166b431b (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(150,2-150,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_129a0e1764bdad0cb82b052e166b431b @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_129a0e1764bdad0cb82b052e166b431b @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_129a0e1764bdad0cb82b052e166b431b))
  :named refinement_kinding_Tm_refine_129a0e1764bdad0cb82b052e166b431b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(150,2-150,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_129a0e1764bdad0cb82b052e166b431b @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(150,2-150,46)
      (=
       (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x2 @x3) @x4)
       (Pulse.Lib.Core.op_Star_Star @x2 (Pulse.Lib.Core.op_Star_Star @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_129a0e1764bdad0cb82b052e166b431b @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_129a0e1764bdad0cb82b052e166b431b))
  :named refinement_interpretation_Tm_refine_129a0e1764bdad0cb82b052e166b431b))
; haseq for Tm_refine_129a0e1764bdad0cb82b052e166b431b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(150,2-150,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_129a0e1764bdad0cb82b052e166b431b @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_129a0e1764bdad0cb82b052e166b431b @x0 @x1 @x2))))
    :qid haseqTm_refine_129a0e1764bdad0cb82b052e166b431b))
  :named haseqTm_refine_129a0e1764bdad0cb82b052e166b431b))

; Encoding query formula : forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). p ** q ** r == (p ** q) ** r ==> p pure_result) ==>
;     (forall (b: Prims.squash (Pulse.Lib.Core.slprop_equiv ((p ** q) ** r) (p ** q ** r)))
;         (any_result: Prims.squash ((p ** q) ** r == p ** q ** r))
;         (any_result: Prims.squash ((p ** q) ** r == p ** q ** r)).
;         p any_result)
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fsti(150,2-150,46)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(149,8-149,40); use=Pulse.Lib.Core.fsti(150,2-150,46)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(149,8-149,40); use=Pulse.Lib.Core.fsti(150,2-150,46)
               (=
                (Pulse.Lib.Core.op_Star_Star @x0 (Pulse.Lib.Core.op_Star_Star @x1 @x2))
                (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x0 @x1) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(150,2-150,46)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(150,2-150,46)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(150,2-150,46)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(150,2-150,46)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fsti(150,2-150,46)
         (forall ((@x4 Term))
          (! (implies
            (HasType
             @x4
             (Prims.squash
              (Pulse.Lib.Core.slprop_equiv
               (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x0 @x1) @x2)
               (Pulse.Lib.Core.op_Star_Star @x0 (Pulse.Lib.Core.op_Star_Star @x1 @x2)))))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fsti(150,2-150,46)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_129a0e1764bdad0cb82b052e166b431b @x0 @x1 @x2))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fsti(150,2-150,46)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Tm_refine_129a0e1764bdad0cb82b052e166b431b @x0 @x1 @x2))
                  ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fsti(150,2-150,46)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fsti(150,2-150,46)
                   (ApplyTT @x3 @x6)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.star_assoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9907290e4d00b3a857e39a2c5149fc74 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(153,2-153,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9907290e4d00b3a857e39a2c5149fc74 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9907290e4d00b3a857e39a2c5149fc74 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9907290e4d00b3a857e39a2c5149fc74))
  :named refinement_kinding_Tm_refine_9907290e4d00b3a857e39a2c5149fc74))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(153,2-153,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9907290e4d00b3a857e39a2c5149fc74 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(153,2-153,43)
      (= (Pulse.Lib.Core.op_Star_Star @x2 @x3) (Pulse.Lib.Core.op_Star_Star @x3 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9907290e4d00b3a857e39a2c5149fc74 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9907290e4d00b3a857e39a2c5149fc74))
  :named refinement_interpretation_Tm_refine_9907290e4d00b3a857e39a2c5149fc74))
; haseq for Tm_refine_9907290e4d00b3a857e39a2c5149fc74
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(153,2-153,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9907290e4d00b3a857e39a2c5149fc74 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9907290e4d00b3a857e39a2c5149fc74 @x0 @x1))))
    :qid haseqTm_refine_9907290e4d00b3a857e39a2c5149fc74))
  :named haseqTm_refine_9907290e4d00b3a857e39a2c5149fc74))

; Encoding query formula : forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). p ** q == q ** p ==> p pure_result) ==>
;     (forall (b: Prims.squash (Pulse.Lib.Core.slprop_equiv (p ** q) (q ** p)))
;         (any_result: Prims.squash (p ** q == q ** p))
;         (any_result: Prims.squash (p ** q == q ** p)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_comm’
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
      (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fsti(153,2-153,43)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(152,8-152,26); use=Pulse.Lib.Core.fsti(153,2-153,43)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(152,8-152,26); use=Pulse.Lib.Core.fsti(153,2-153,43)
               (= (Pulse.Lib.Core.op_Star_Star @x0 @x1) (Pulse.Lib.Core.op_Star_Star @x1 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(153,2-153,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(153,2-153,43)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(153,2-153,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(153,2-153,43)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fsti(153,2-153,43)
         (forall ((@x3 Term))
          (! (implies
            (HasType
             @x3
             (Prims.squash
              (Pulse.Lib.Core.slprop_equiv
               (Pulse.Lib.Core.op_Star_Star @x0 @x1)
               (Pulse.Lib.Core.op_Star_Star @x1 @x0))))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fsti(153,2-153,43)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_9907290e4d00b3a857e39a2c5149fc74 @x0 @x1))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fsti(153,2-153,43)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (Tm_refine_9907290e4d00b3a857e39a2c5149fc74 @x0 @x1))
                  ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fsti(153,2-153,43)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fsti(153,2-153,43)
                   (ApplyTT @x2 @x5)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.star_comm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(156,2-156,41)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a))
  :named refinement_kinding_Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(156,2-156,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(156,2-156,41)
      (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x2) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a @x2)))
    :qid refinement_interpretation_Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a))
  :named refinement_interpretation_Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a))
; haseq for Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(156,2-156,41)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a @x0))))
    :qid haseqTm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a))
  :named haseqTm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a))

; Encoding query formula : forall (p: Pulse.Lib.Core.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). Pulse.Lib.Core.emp ** p == p ==> p pure_result) ==>
;     (forall (b: Prims.squash (Pulse.Lib.Core.slprop_equiv (Pulse.Lib.Core.emp ** p) p))
;         (any_result: Prims.squash (Pulse.Lib.Core.emp ** p == p))
;         (any_result: Prims.squash (Pulse.Lib.Core.emp ** p == p)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let emp_unit’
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
      (HasType @x0 Pulse.Lib.Core.slprop)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fsti(156,2-156,41)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(155,8-155,23); use=Pulse.Lib.Core.fsti(156,2-156,41)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(155,8-155,23); use=Pulse.Lib.Core.fsti(156,2-156,41)
               (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x0) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(156,2-156,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(156,2-156,41)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(156,2-156,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(156,2-156,41)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fsti(156,2-156,41)
         (forall ((@x2 Term))
          (! (implies
            (HasType
             @x2
             (Prims.squash
              (Pulse.Lib.Core.slprop_equiv
               (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x0)
               @x0)))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fsti(156,2-156,41)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a @x0))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fsti(156,2-156,41)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 (Tm_refine_18b1c21dd68ef23d252ffee0e8eb1f2a @x0))
                  ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fsti(156,2-156,41)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fsti(156,2-156,41)
                   (ApplyTT @x1 @x4)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.emp_unit, 1)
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
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;             p ** q ** r == (p ** q) ** r) /\
;         (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop). p ** q == q ** p) /\
;         (forall (p: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** p == p) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: Pulse.Lib.Core.slprop) (y: Pulse.Lib.Core.slprop) (z: Pulse.Lib.Core.slprop).
;             x ** y ** z == (x ** y) ** z) ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: Pulse.Lib.Core.slprop) (y: Pulse.Lib.Core.slprop). x ** y == y ** x) ==>
;             (forall (pure_result: Prims.unit).
;                 (forall (x: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** x == x) ==> p pure_result)
;         ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_equivs’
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
      (HasType @x0 Prims.unit)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fsti(163,2-167,3)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(159,6-159,52); use=Pulse.Lib.Core.fsti(163,2-167,3)
              (forall ((@x3 Term) (@x4 Term) (@x5 Term))
               (! (implies
                 (and
                  (HasType @x3 Pulse.Lib.Core.slprop)
                  (HasType @x4 Pulse.Lib.Core.slprop)
                  (HasType @x5 Pulse.Lib.Core.slprop))
                 ;; def=Pulse.Lib.Core.fsti(159,21-159,51); use=Pulse.Lib.Core.fsti(163,2-167,3)
                 (or
                  label_2
                  ;; def=Pulse.Lib.Core.fsti(159,21-159,51); use=Pulse.Lib.Core.fsti(163,2-167,3)
                  (=
                   (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.Core.op_Star_Star @x4 @x5))
                   (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x3 @x4) @x5))))
                :qid @query.3))
              ;; def=Pulse.Lib.Core.fsti(160,6-160,36); use=Pulse.Lib.Core.fsti(163,2-167,3)
              (forall ((@x3 Term) (@x4 Term))
               (! (implies
                 (and (HasType @x3 Pulse.Lib.Core.slprop) (HasType @x4 Pulse.Lib.Core.slprop))
                 ;; def=Pulse.Lib.Core.fsti(160,19-160,35); use=Pulse.Lib.Core.fsti(163,2-167,3)
                 (or
                  label_3
                  ;; def=Pulse.Lib.Core.fsti(160,19-160,35); use=Pulse.Lib.Core.fsti(163,2-167,3)
                  (= (Pulse.Lib.Core.op_Star_Star @x3 @x4) (Pulse.Lib.Core.op_Star_Star @x4 @x3))))
                :qid @query.4))
              ;; def=Pulse.Lib.Core.fsti(161,6-161,31); use=Pulse.Lib.Core.fsti(163,2-167,3)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Core.fsti(161,17-161,30); use=Pulse.Lib.Core.fsti(163,2-167,3)
                 (or
                  label_4
                  ;; def=Pulse.Lib.Core.fsti(161,17-161,30); use=Pulse.Lib.Core.fsti(163,2-167,3)
                  (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x3) @x3)))
                :qid @query.5)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(163,2-167,3)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(163,2-167,3)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(163,2-167,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(163,2-167,3)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fsti(164,4-164,18)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.Classical.fsti(252,12-252,56); use=Pulse.Lib.Core.fsti(164,4-164,18)
             (forall ((@x3 Term) (@x4 Term) (@x5 Term))
              (! (implies
                (and
                 (HasType @x3 Pulse.Lib.Core.slprop)
                 (HasType @x4 Pulse.Lib.Core.slprop)
                 (HasType @x5 Pulse.Lib.Core.slprop))
                ;; def=Pulse.Lib.Core.fsti(149,8-149,40); use=Pulse.Lib.Core.fsti(164,4-164,18)
                (=
                 (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.Core.op_Star_Star @x4 @x5))
                 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x3 @x4) @x5)))
               :qid @query.7)))
            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fsti(165,4-165,18)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Prims.unit)
                ;; def=FStar.Classical.fsti(233,12-233,43); use=Pulse.Lib.Core.fsti(165,4-165,18)
                (forall ((@x4 Term) (@x5 Term))
                 (! (implies
                   (and (HasType @x4 Pulse.Lib.Core.slprop) (HasType @x5 Pulse.Lib.Core.slprop))
                   ;; def=Pulse.Lib.Core.fsti(152,8-152,26); use=Pulse.Lib.Core.fsti(165,4-165,18)
                   (= (Pulse.Lib.Core.op_Star_Star @x4 @x5) (Pulse.Lib.Core.op_Star_Star @x5 @x4)))
                  :qid @query.9)))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fsti(166,4-166,16)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.unit)
                   ;; def=FStar.Classical.fsti(197,12-197,32); use=Pulse.Lib.Core.fsti(166,4-166,16)
                   (forall ((@x5 Term))
                    (! (implies
                      (HasType @x5 Pulse.Lib.Core.slprop)
                      ;; def=Pulse.Lib.Core.fsti(155,8-155,23); use=Pulse.Lib.Core.fsti(166,4-166,16)
                      (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x5) @x5))
                     :qid @query.11)))
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(166,4-166,16)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(166,4-166,16)
                   (ApplyTT @x1 @x4)))
                 :qid @query.10)))
              :qid @query.8)))
           :qid @query.6)))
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

; QUERY ID: (Pulse.Lib.Core.slprop_equivs, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.elift2 (Universe Universe Universe Term Term Term Term Term Term) Term)
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.GhostSet.complement (Universe Term Term) Term)
(declare-fun FStar.GhostSet.intersect (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.singleton (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.mem_iname (Term Term) Term)
(declare-fun Pulse.Lib.Core.mem_inv (Term Term) Term)
(declare-fun Pulse.Lib.Core.remove_inv (Term Term) Term)
(declare-fun Pulse.Lib.Core.single (Term) Term)
(declare-fun PulseCore.Action.iref () Term)
(declare-fun Tm_abs_d9c46c7c0075d5728f3a77d6608ed134 () Term)
; e: GhostSet.set iname -> i: iname -> Prims.GTot bool
(declare-fun Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e () Term)
; _: a -> _: b -> Prims.GTot c
(declare-fun
 Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62
 (Term Term Term Universe Universe Universe)
 Term)
(declare-fun
 Tm_refine_25f76c13afeaf7db22f9132c65aa31d3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; interpretation_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62
;;; Fact-ids: Name FStar.Ghost.elift2; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(90,13-90,20); use=FStar.Ghost.fsti(90,33-90,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x1 @x2 @x3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Ghost.fsti(90,13-90,20); use=FStar.Ghost.fsti(90,33-90,49)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x7) @x8) @x3))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Ghost_interpretation_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x1 @x2 @x3 @u4 @u5 @u6)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
; interpretation_Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e
;;; Fact-ids: Name Pulse.Lib.Core.mem_iname; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(180,32-180,37); use=Pulse.Lib.Core.fsti(193,51-193,57)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e)
     (and
      ;; def=Pulse.Lib.Core.fsti(180,32-180,37); use=Pulse.Lib.Core.fsti(193,51-193,57)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
          (HasType @x2 Pulse.Lib.Core.iname))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.Core_interpretation_Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e))
    :qid Pulse.Lib.Core_interpretation_Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e))
  :named Pulse.Lib.Core_interpretation_Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e))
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Equation for Pulse.Lib.Core.iname
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.iname PulseCore.Action.iref) :named equation_Pulse.Lib.Core.iname))
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; Equation for Pulse.Lib.Core.mem_iname
;;; Fact-ids: Name Pulse.Lib.Core.mem_iname; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(193,4-193,13); use=Pulse.Lib.Core.fsti(193,4-193,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.mem_iname @x0 @x1)
     (FStar.Ghost.elift2
      U_zero
      U_zero
      U_zero
      (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname)
      Pulse.Lib.Core.iname
      Prims.bool
      Tm_abs_d9c46c7c0075d5728f3a77d6608ed134
      (FStar.Ghost.hide U_zero (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname) @x0)
      (FStar.Ghost.hide U_zero Pulse.Lib.Core.iname @x1)))
    :pattern ((Pulse.Lib.Core.mem_iname @x0 @x1))
    :qid equation_Pulse.Lib.Core.mem_iname))
  :named equation_Pulse.Lib.Core.mem_iname))
; Equation for Pulse.Lib.Core.mem_inv
;;; Fact-ids: Name Pulse.Lib.Core.mem_inv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(194,4-194,11); use=Pulse.Lib.Core.fsti(194,4-194,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.mem_inv @x0 @x1)
     (FStar.Ghost.reveal U_zero Prims.bool (Pulse.Lib.Core.mem_iname @x0 @x1)))
    :pattern ((Pulse.Lib.Core.mem_inv @x0 @x1))
    :qid equation_Pulse.Lib.Core.mem_inv))
  :named equation_Pulse.Lib.Core.mem_inv))
; Equation for Pulse.Lib.Core.remove_inv
;;; Fact-ids: Name Pulse.Lib.Core.remove_inv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(198,4-198,14); use=Pulse.Lib.Core.fsti(198,4-198,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.remove_inv @x0 @x1)
     (FStar.GhostSet.intersect
      U_zero
      Pulse.Lib.Core.iname
      (FStar.GhostSet.complement U_zero Pulse.Lib.Core.iname (Pulse.Lib.Core.single @x1))
      @x0))
    :pattern ((Pulse.Lib.Core.remove_inv @x0 @x1))
    :qid equation_Pulse.Lib.Core.remove_inv))
  :named equation_Pulse.Lib.Core.remove_inv))
; Equation for Pulse.Lib.Core.single
;;; Fact-ids: Name Pulse.Lib.Core.single; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(196,4-196,10); use=Pulse.Lib.Core.fsti(196,4-196,10)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.single @x0) (FStar.GhostSet.singleton U_zero Pulse.Lib.Core.iname @x0))
    :pattern ((Pulse.Lib.Core.single @x0))
    :qid equation_Pulse.Lib.Core.single))
  :named equation_Pulse.Lib.Core.single))
; Equation for PulseCore.Action.iref
;;; Fact-ids: Name PulseCore.Action.iref; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.iref PulseCore.IndirectionTheorySep.iref)
  :named equation_PulseCore.Action.iref))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
; haseq for Tm_refine_25f76c13afeaf7db22f9132c65aa31d3
;;; Fact-ids: Name FStar.Ghost.elift2; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(91,10-91,61); use=FStar.Ghost.fsti(91,10-91,61)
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
   (! (iff
     (Valid
      (Prims.hasEq
       @u0
       (Tm_refine_25f76c13afeaf7db22f9132c65aa31d3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq @u0 (FStar.Ghost.erased @u0 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq
        @u0
        (Tm_refine_25f76c13afeaf7db22f9132c65aa31d3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_25f76c13afeaf7db22f9132c65aa31d3))
  :named haseqTm_refine_25f76c13afeaf7db22f9132c65aa31d3))
; interpretation_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134
;;; Fact-ids: Name Pulse.Lib.Core.mem_iname; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(193,70-193,86); use=Pulse.Lib.Core.fsti(193,70-193,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_d9c46c7c0075d5728f3a77d6608ed134 @x0) @x1)
     (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x1 @x0))
    :pattern ((ApplyTT (ApplyTT Tm_abs_d9c46c7c0075d5728f3a77d6608ed134 @x0) @x1))
    :qid interpretation_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134))
  :named interpretation_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134))
; kinding_Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e
;;; Fact-ids: Name Pulse.Lib.Core.mem_iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e))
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
; Lemma: FStar.GhostSet.mem_complement
;;; Fact-ids: Name FStar.GhostSet.mem_complement; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     ;; def=FStar.GhostSet.fsti(68,12-68,50); use=FStar.GhostSet.fsti(68,12-68,50)
     (=
      (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.complement @u0 @x1 @x3))
      (Prims.op_Negation (FStar.GhostSet.mem @u0 @x1 @x2 @x3))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.complement @u0 @x1 @x3)))
    :qid lemma_FStar.GhostSet.mem_complement))
  :named lemma_FStar.GhostSet.mem_complement))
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
; Lemma: FStar.GhostSet.mem_intersect
;;; Fact-ids: Name FStar.GhostSet.mem_intersect; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      (HasType @x4 (FStar.GhostSet.set @u0 @x1)))
     ;; def=FStar.GhostSet.fsti(63,12-63,62); use=FStar.GhostSet.fsti(63,12-63,62)
     (=
      (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.intersect @u0 @x1 @x3 @x4))
      (Prims.op_AmpAmp (FStar.GhostSet.mem @u0 @x1 @x2 @x3) (FStar.GhostSet.mem @u0 @x1 @x2 @x4))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.intersect @u0 @x1 @x3 @x4)))
    :qid lemma_FStar.GhostSet.mem_intersect))
  :named lemma_FStar.GhostSet.mem_intersect))
; Lemma: FStar.GhostSet.mem_singleton
;;; Fact-ids: Name FStar.GhostSet.mem_singleton; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     ;; def=FStar.GhostSet.fsti(53,12-53,45); use=FStar.GhostSet.fsti(53,12-53,45)
     (iff
      ;; def=FStar.GhostSet.fsti(53,13-53,32); use=FStar.GhostSet.fsti(53,13-53,32)
      (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x3 (FStar.GhostSet.singleton @u0 @x1 @x2)))
      ;; def=FStar.GhostSet.fsti(53,38-53,44); use=FStar.GhostSet.fsti(53,38-53,44)
      (= @x2 @x3)))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x3 (FStar.GhostSet.singleton @u0 @x1 @x2)))
    :qid lemma_FStar.GhostSet.mem_singleton))
  :named lemma_FStar.GhostSet.mem_singleton))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.elift2; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(91,10-91,61); use=FStar.Ghost.fsti(91,10-91,61)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_25f76c13afeaf7db22f9132c65aa31d3 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x5))
      ;; def=FStar.Ghost.fsti(91,24-91,59); use=FStar.Ghost.fsti(91,24-91,59)
      (=
       (FStar.Ghost.reveal @u2 @x5 @x1)
       (ApplyTT (ApplyTT @x6 (FStar.Ghost.reveal @u3 @x7 @x8)) (FStar.Ghost.reveal @u4 @x9 @x10)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_25f76c13afeaf7db22f9132c65aa31d3 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_25f76c13afeaf7db22f9132c65aa31d3))
  :named refinement_interpretation_Tm_refine_25f76c13afeaf7db22f9132c65aa31d3))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.elift2; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(91,10-91,61); use=FStar.Ghost.fsti(91,10-91,61)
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
   (! (HasType
     (Tm_refine_25f76c13afeaf7db22f9132c65aa31d3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_25f76c13afeaf7db22f9132c65aa31d3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_25f76c13afeaf7db22f9132c65aa31d3))
  :named refinement_kinding_Tm_refine_25f76c13afeaf7db22f9132c65aa31d3))
; free var typing
;;; Fact-ids: Name FStar.Ghost.elift2; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(90,4-90,10); use=FStar.Ghost.fsti(90,4-90,10)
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
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x3 @x4 @x5 @u0 @u1 @u2))
      (HasType @x7 (FStar.Ghost.erased @u0 @x3))
      (HasType @x8 (FStar.Ghost.erased @u1 @x4)))
     (HasType
      (FStar.Ghost.elift2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (Tm_refine_25f76c13afeaf7db22f9132c65aa31d3 @u2 @u0 @u1 @x5 @x6 @x3 @x7 @x4 @x8)))
    :pattern ((FStar.Ghost.elift2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.Ghost.elift2))
  :named typing_FStar.Ghost.elift2))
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
;;; Fact-ids: Name FStar.GhostSet.complement; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(34,4-34,14); use=FStar.GhostSet.fsti(34,4-34,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.complement @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.complement @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.complement))
  :named typing_FStar.GhostSet.complement))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.intersect; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(33,4-33,13); use=FStar.GhostSet.fsti(33,4-33,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.intersect @u0 @x1 @x2 @x3) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.intersect @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.intersect))
  :named typing_FStar.GhostSet.intersect))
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
;;; Fact-ids: Name FStar.GhostSet.singleton; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(31,4-31,13); use=FStar.GhostSet.fsti(31,4-31,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.GhostSet.singleton @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.singleton @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.singleton))
  :named typing_FStar.GhostSet.singleton))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.mem_iname; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(193,4-193,13); use=Pulse.Lib.Core.fsti(193,4-193,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.iname))
     (HasType (Pulse.Lib.Core.mem_iname @x0 @x1) (FStar.Ghost.erased U_zero Prims.bool)))
    :pattern ((Pulse.Lib.Core.mem_iname @x0 @x1))
    :qid typing_Pulse.Lib.Core.mem_iname))
  :named typing_Pulse.Lib.Core.mem_iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.mem_inv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(194,4-194,11); use=Pulse.Lib.Core.fsti(194,4-194,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.iname))
     (HasType (Pulse.Lib.Core.mem_inv @x0 @x1) Prims.bool))
    :pattern ((Pulse.Lib.Core.mem_inv @x0 @x1))
    :qid typing_Pulse.Lib.Core.mem_inv))
  :named typing_Pulse.Lib.Core.mem_inv))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.remove_inv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(198,4-198,14); use=Pulse.Lib.Core.fsti(198,4-198,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.iname))
     (HasType (Pulse.Lib.Core.remove_inv @x0 @x1) Pulse.Lib.Core.inames))
    :pattern ((Pulse.Lib.Core.remove_inv @x0 @x1))
    :qid typing_Pulse.Lib.Core.remove_inv))
  :named typing_Pulse.Lib.Core.remove_inv))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.single; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(196,4-196,10); use=Pulse.Lib.Core.fsti(196,4-196,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.iname)
     (HasType (Pulse.Lib.Core.single @x0) Pulse.Lib.Core.inames))
    :pattern ((Pulse.Lib.Core.single @x0))
    :qid typing_Pulse.Lib.Core.single))
  :named typing_Pulse.Lib.Core.single))
; free var typing
;;; Fact-ids: Name PulseCore.Action.iref; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.iref (Tm_type U_zero)) :named typing_PulseCore.Action.iref))
; typing_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134
;;; Fact-ids: Name Pulse.Lib.Core.mem_iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Tm_abs_d9c46c7c0075d5728f3a77d6608ed134 Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e)
  :named typing_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (e: Pulse.Lib.Core.inames) (i: Pulse.Lib.Core.iname).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Prims.op_Negation (Pulse.Lib.Core.mem_inv (Pulse.Lib.Core.remove_inv e i) i) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inv_disjointness_remove_i_i’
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
      (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.iname))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fsti(201,47-201,49)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              (or
               label_2
               (not
                (BoxBool_proj_0 (Pulse.Lib.Core.mem_inv (Pulse.Lib.Core.remove_inv @x0 @x1) @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(201,47-201,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(201,47-201,49)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(201,47-201,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fsti(201,47-201,49)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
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

; QUERY ID: (Pulse.Lib.Core.inv_disjointness_remove_i_i, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.equal (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.union (Universe Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.join_inames (Term Term) Term)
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
; Equation for Pulse.Lib.Core.join_inames
;;; Fact-ids: Name Pulse.Lib.Core.join_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(184,4-184,15); use=Pulse.Lib.Core.fsti(184,4-184,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.join_inames @x0 @x1)
     (FStar.GhostSet.union U_zero Pulse.Lib.Core.iname @x0 @x1))
    :pattern ((Pulse.Lib.Core.join_inames @x0 @x1))
    :qid equation_Pulse.Lib.Core.join_inames))
  :named equation_Pulse.Lib.Core.join_inames))
; Lemma: FStar.GhostSet.lemma_equal_elim
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_elim; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fsti(97,14-97,27)
      (Valid
       ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fsti(97,14-97,27)
       (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(98,14-98,24); use=FStar.GhostSet.fsti(98,14-98,24)
     (= @x2 @x3))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_elim))
  :named lemma_FStar.GhostSet.lemma_equal_elim))
; Lemma: FStar.GhostSet.lemma_equal_intro
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_intro; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(92,15-92,46); use=FStar.GhostSet.fsti(92,15-92,46)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(92,26-92,45); use=FStar.GhostSet.fsti(92,26-92,45)
         (= (FStar.GhostSet.mem @u0 @x1 @x4 @x2) (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.lemma_equal_intro.1)))
     ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fsti(93,13-93,26)
     (Valid
      ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fsti(93,13-93,26)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_intro))
  :named lemma_FStar.GhostSet.lemma_equal_intro))
; Lemma: FStar.GhostSet.lemma_equal_refl
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_refl; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(102,14-102,24); use=FStar.GhostSet.fsti(102,14-102,24)
      (= @x2 @x3))
     ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fsti(103,14-103,27)
     (Valid
      ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fsti(103,14-103,27)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_refl))
  :named lemma_FStar.GhostSet.lemma_equal_refl))
; Lemma: FStar.GhostSet.mem_union
;;; Fact-ids: Name FStar.GhostSet.mem_union; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      (HasType @x4 (FStar.GhostSet.set @u0 @x1)))
     ;; def=FStar.GhostSet.fsti(58,12-58,58); use=FStar.GhostSet.fsti(58,12-58,58)
     (=
      (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4))
      (Prims.op_BarBar (FStar.GhostSet.mem @u0 @x1 @x2 @x3) (FStar.GhostSet.mem @u0 @x1 @x2 @x4))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4)))
    :qid lemma_FStar.GhostSet.mem_union))
  :named lemma_FStar.GhostSet.mem_union))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.equal; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(23,4-23,9); use=FStar.GhostSet.fsti(23,4-23,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.equal))
  :named typing_FStar.GhostSet.equal))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(32,4-32,9); use=FStar.GhostSet.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.union @u0 @x1 @x2 @x3) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.union @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.union))
  :named typing_FStar.GhostSet.union))
; free var typing
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_BarBar @x0 @x1) Prims.bool))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid typing_Prims.op_BarBar))
  :named typing_Prims.op_BarBar))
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
;;; Fact-ids: Name Pulse.Lib.Core.join_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(184,4-184,15); use=Pulse.Lib.Core.fsti(184,4-184,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.inames))
     (HasType (Pulse.Lib.Core.join_inames @x0 @x1) Pulse.Lib.Core.inames))
    :pattern ((Pulse.Lib.Core.join_inames @x0 @x1))
    :qid typing_Pulse.Lib.Core.join_inames))
  :named typing_Pulse.Lib.Core.join_inames))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (is: FStar.GhostSet.set Pulse.Lib.Core.iname).
;   (* - Could not prove post-condition *)
;   (forall (x: Pulse.Lib.Core.iname).
;       FStar.GhostSet.mem x (Pulse.Lib.Core.join_inames is Pulse.Lib.Core.emp_inames) =
;       FStar.GhostSet.mem x is) /\
;   (forall (pure_result: Prims.unit).
;       FStar.GhostSet.equal (Pulse.Lib.Core.join_inames is Pulse.Lib.Core.emp_inames) is ==>
;       (forall (x: Pulse.Lib.Core.iname).
;           FStar.GhostSet.mem x (Pulse.Lib.Core.join_inames Pulse.Lib.Core.emp_inames is) =
;           FStar.GhostSet.mem x is))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_emp’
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
      (HasType @x0 (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Core.fst(134,11-134,28)
      (and
       ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.Core.fst(134,11-134,28)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 Pulse.Lib.Core.iname)
          ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Core.fst(134,11-134,28)
          (or
           label_1
           ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Core.fst(134,11-134,28)
           (=
            (FStar.GhostSet.mem
             U_zero
             Pulse.Lib.Core.iname
             @x1
             (Pulse.Lib.Core.join_inames @x0 (Pulse.Lib.Core.emp_inames Dummy_value)))
            (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x1 @x0))))
         :qid @query.1))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(134,11-134,28)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.unit)
           ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Core.fst(134,11-134,28)
           (Valid
            ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Core.fst(134,11-134,28)
            (FStar.GhostSet.equal
             U_zero
             Pulse.Lib.Core.iname
             (Pulse.Lib.Core.join_inames @x0 (Pulse.Lib.Core.emp_inames Dummy_value))
             @x0)))
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.Core.fst(135,11-135,28)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Pulse.Lib.Core.iname)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Core.fst(135,11-135,28)
             (or
              label_2
              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Core.fst(135,11-135,28)
              (=
               (FStar.GhostSet.mem
                U_zero
                Pulse.Lib.Core.iname
                @x2
                (Pulse.Lib.Core.join_inames (Pulse.Lib.Core.emp_inames Dummy_value) @x0))
               (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x2 @x0))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.join_emp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.add_inv (Term Term) Term)
; Equation for Pulse.Lib.Core.add_inv
;;; Fact-ids: Name Pulse.Lib.Core.add_inv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(197,4-197,11); use=Pulse.Lib.Core.fsti(197,4-197,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.add_inv @x0 @x1)
     (FStar.GhostSet.union U_zero Pulse.Lib.Core.iname (Pulse.Lib.Core.single @x1) @x0))
    :pattern ((Pulse.Lib.Core.add_inv @x0 @x1))
    :qid equation_Pulse.Lib.Core.add_inv))
  :named equation_Pulse.Lib.Core.add_inv))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.add_inv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(197,4-197,11); use=Pulse.Lib.Core.fsti(197,4-197,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.iname))
     (HasType (Pulse.Lib.Core.add_inv @x0 @x1) Pulse.Lib.Core.inames))
    :pattern ((Pulse.Lib.Core.add_inv @x0 @x1))
    :qid typing_Pulse.Lib.Core.add_inv))
  :named typing_Pulse.Lib.Core.add_inv))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (i: Pulse.Lib.Core.iname) (is: Pulse.Lib.Core.inames).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.GhostSet.mem i is /\
;     (forall (pure_result: Prims.unit). Pulse.Lib.Core.add_inv is i == is ==> p pure_result) ==>
;     (forall (x: Pulse.Lib.Core.iname).
;         FStar.GhostSet.mem x (Pulse.Lib.Core.add_inv is i) = FStar.GhostSet.mem x is) /\
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.equal (Pulse.Lib.Core.add_inv is i) is ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_already_there’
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
      (and (HasType @x0 Pulse.Lib.Core.iname) (HasType @x1 Pulse.Lib.Core.inames))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.Core.fsti(206,20-206,37); use=Pulse.Lib.Core.fst(137,29-137,73)
          (BoxBool_proj_0 (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(137,29-137,73)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(207,19-207,37); use=Pulse.Lib.Core.fst(137,29-137,73)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(207,19-207,37); use=Pulse.Lib.Core.fst(137,29-137,73)
               (= (Pulse.Lib.Core.add_inv @x1 @x0) @x1)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(137,29-137,73)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(137,29-137,73)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(137,29-137,73)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(137,29-137,73)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Core.fst(137,29-137,73)
         (and
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.Core.fst(137,38-137,55)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Pulse.Lib.Core.iname)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Core.fst(137,38-137,55)
             (or
              label_3
              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.Core.fst(137,38-137,55)
              (=
               (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x3 (Pulse.Lib.Core.add_inv @x1 @x0))
               (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x3 @x1))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(137,29-137,73)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Core.fst(137,38-137,55)
              (Valid
               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.Core.fst(137,38-137,55)
               (FStar.GhostSet.equal
                U_zero
                Pulse.Lib.Core.iname
                (Pulse.Lib.Core.add_inv @x1 @x0)
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(137,29-137,73)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(137,29-137,73)
              (ApplyTT @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.Core.add_already_there, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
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
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Pulse.Lib.Core.stt (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Raise.raisable (Universe Universe) Term)
(declare-fun Pulse.Lib.Raise.raisable_inst (Universe Universe) Term)
(declare-fun Pulse.Lib.Raise.raise_t (Universe Universe Term Term) Term)
(declare-fun PulseCore.HoareStateMonad.ens_t (Universe Universe Term Term) Term)
(declare-fun PulseCore.HoareStateMonad.req_t (Universe Term) Term)
(declare-fun PulseCore.HoareStateMonad.st (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.lower (Universe Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.stt (Universe Term Term Term) Term)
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
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__s (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__star (Universe Term) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__star@tok (Universe) Term)
; token
(declare-fun PulseCore.Semantics.action@tok (Universe Universe) Term)
(declare-fun PulseCore.Semantics.as_post (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.m (Universe Universe Universe Term Term Term Term) Term)
; token
(declare-fun PulseCore.Semantics.m@tok (Universe Universe Universe) Term)
(declare-fun PulseCore.Semantics.st_sep (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.Semantics.st_sep_aux (Universe Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_439291eb40d9ce9b18b4447b3a42943d (Term Universe Term Universe Term Term) Term)
(declare-fun Tm_abs_5d661bc29de5f662578799836804c095 (Term Universe) Term)
(declare-fun Tm_abs_98d2b5c72d6e9d2a217f21298096b281 (Term Universe Universe Term) Term)
(declare-fun Tm_abs_9d6e553e83c4aa6e53b943eb9151e741 (Term Universe Term Universe Term) Term)
(declare-fun Tm_abs_a203691f351850021469775afca4b410 (Universe Term Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_e97c535ebdea66bb674cbae04d3b7e10 (Universe Term Term Universe Term Term) Term)
; s0: st.s -> Prims.prop
(declare-fun Tm_arrow_149a69c201b89e3cb9271fd5cd6cccbe (Universe Term) Term)
; projectee: state -> _: projectee.s -> Prims.GTot Prims.int
(declare-fun Tm_arrow_16b5d5fd47ae926c813ae9a7ba43a304 (Universe) Term)
; s0: st.s -> x: a -> s1: st.s -> Prims.prop
(declare-fun Tm_arrow_21908728c1fd98e833474c735f756707 (Universe Term Term Universe) Term)
; _: a -> st.pred
(declare-fun Tm_arrow_2ffec2e94d23486cd8c6f881a3b77379 (Term Universe Term Universe) Term)
; _: projectee.s -> projectee.pred
(declare-fun Tm_arrow_3f20df57b7f3a42fec6bc138bf724d62 (Universe Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; projectee: state -> _: projectee.pred -> _: projectee.pred -> projectee.pred
(declare-fun Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 (Universe) Term)
; frame: st.pred -> st_sep st a (st.star pre frame) (fun x -> st.star (post x) frame)
(declare-fun Tm_arrow_9867f554613998bda643e2841f361941 (Universe Term Universe Term Term Term) Term)
; x: a -> m a (post x) post
(declare-fun Tm_arrow_b6eeac98b3632a61a6f6090bc79fd845 (Universe Universe Universe) Term)
; projectee: state -> _: projectee.s -> projectee.pred
(declare-fun Tm_arrow_c48d805f0915885b4c0ef6025e6951f4 (Universe) Term)
; _: s -> _: a -> _: s -> Prims.prop
(declare-fun Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d (Term Term Universe Universe) Term)
; projectee: state -> _: projectee.pred -> _: projectee.s -> Prims.prop
(declare-fun Tm_arrow_e78bfade9df6e59c144e6e6bc407b653 (Universe) Term)
; s0: s{pre s0} -> res: (a & s){post s0 res._1 res._2}
(declare-fun Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 (Universe Term Term Universe Term Term) Term)
; _: projectee.pred -> _: projectee.pred -> projectee.pred
(declare-fun Tm_arrow_f07461e28a890c2e4de09153f332cd5b (Universe Term) Term)
; _: projectee.pred -> _: projectee.s -> Prims.prop
(declare-fun Tm_arrow_f5bd7b768802f0385b37c0452a8cd03a (Universe Term) Term)
; _: a -> Type
(declare-fun Tm_arrow_fb4ca983f54519b471c3e0b48e072ae6 (Term Universe) Term)
; _: projectee.s -> Prims.GTot Prims.int
(declare-fun Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 (Universe Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_2da9f3b347459b65d2b2b88958ad0770 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 (Universe Universe) Term)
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
; Equation for Pulse.Lib.Core.stt
;;; Fact-ids: Name Pulse.Lib.Core.stt; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(142,4-142,7); use=Pulse.Lib.Core.fst(142,4-142,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.stt @u0 @x1 @x2 @x3) (PulseCore.InstantiatedSemantics.stt @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.stt @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.stt))
  :named equation_Pulse.Lib.Core.stt))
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
; kinding_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__star; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927))
  :named kinding_Tm_arrow_85d14c8aaa6e677356a89c9fd9ee0927))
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
; kinding_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449
;;; Fact-ids: Name PulseCore.Semantics.__proj__Mkstate__item__budget; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-57,23); use=PulseCore.Semantics.fst(55,5-57,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449))
  :named kinding_Tm_ghost_arrow_51a9c58a768a8a6d553a1fbee2e34449))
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
;;; Fact-ids: Name Pulse.Lib.Core.stt; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(142,4-142,7); use=Pulse.Lib.Core.fst(142,4-142,7)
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (pre1: Pulse.Lib.Core.slprop)
;   (pre2: Pulse.Lib.Core.slprop)
;   (post1: (_: a -> Pulse.Lib.Core.slprop))
;   (post2: (_: a -> Pulse.Lib.Core.slprop))
;   (pf1: Prims.squash (Pulse.Lib.Core.slprop_equiv pre1 pre2))
;   (pf2: Prims.squash (Pulse.Lib.Core.slprop_post_equiv post1 post2)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         fn
;           requires pre1
;           returns _ret : a
;           ensures post1 _ret ==
;         fn
;           requires pre2
;           returns _ret : a
;           ensures post2 _ret ==>
;         p pure_result) ==>
;     (forall (b: Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv pre1 pre2))
;         (b: Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv post1 post2))
;         (pure_result: Prims.unit).
;         PulseCore.InstantiatedSemantics.stt a pre1 post1 ==
;         PulseCore.InstantiatedSemantics.stt a pre2 post2 ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let conv_stt’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x1 @x2)))
       (HasType @x6 (Prims.squash (Pulse.Lib.Core.slprop_post_equiv a @x0 @x3 @x4))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(147,23-147,48)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(259,8-259,46); use=Pulse.Lib.Core.fst(147,23-147,48)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(259,8-259,46); use=Pulse.Lib.Core.fst(147,23-147,48)
               (= (Pulse.Lib.Core.stt a @x0 @x1 @x3) (Pulse.Lib.Core.stt a @x0 @x2 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(147,23-147,48)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(147,23-147,48)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(147,23-147,48)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(147,23-147,48)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(147,23-147,48)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 (Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv @x1 @x2)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(147,23-147,48)
            (forall ((@x9 Term))
             (! (implies
               (HasType
                @x9
                (Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv a @x0 @x3 @x4)))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(147,25-147,29)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType @x10 Prims.unit)
                   ;; def=PulseCore.InstantiatedSemantics.fsti(107,8-107,46); use=Pulse.Lib.Core.fst(147,25-147,29)
                   (=
                    (PulseCore.InstantiatedSemantics.stt a @x0 @x1 @x3)
                    (PulseCore.InstantiatedSemantics.stt a @x0 @x2 @x4)))
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(147,25-147,29)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(147,25-147,29)
                   (ApplyTT @x7 @x10)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.conv_stt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.stt_div (Universe Term Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (pre1: Pulse.Lib.Core.slprop)
;   (pre2: Pulse.Lib.Core.slprop)
;   (post1: (_: a -> Pulse.Lib.Core.slprop))
;   (post2: (_: a -> Pulse.Lib.Core.slprop))
;   (pf1: Prims.squash (Pulse.Lib.Core.slprop_equiv pre1 pre2))
;   (pf2: Prims.squash (Pulse.Lib.Core.slprop_post_equiv post1 post2)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         divergent fn
;           requires pre1
;           returns _ret : a
;           ensures post1 _ret ==
;         divergent fn
;           requires pre2
;           returns _ret : a
;           ensures post2 _ret ==>
;         p pure_result) ==>
;     (forall (b: Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv pre1 pre2))
;         (b: Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv post1 post2))
;         (pure_result: Prims.unit).
;         PulseCore.InstantiatedSemantics.stt a pre1 post1 ==
;         PulseCore.InstantiatedSemantics.stt a pre2 post2 ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let conv_stt_div’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Prims.squash (Pulse.Lib.Core.slprop_equiv @x1 @x2)))
       (HasType @x6 (Prims.squash (Pulse.Lib.Core.slprop_post_equiv a @x0 @x3 @x4))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(153,27-153,52)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(310,8-310,54); use=Pulse.Lib.Core.fst(153,27-153,52)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(310,8-310,54); use=Pulse.Lib.Core.fst(153,27-153,52)
               (= (Pulse.Lib.Core.stt_div a @x0 @x1 @x3) (Pulse.Lib.Core.stt_div a @x0 @x2 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(153,27-153,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(153,27-153,52)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(153,27-153,52)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(153,27-153,52)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(153,27-153,52)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 (Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv @x1 @x2)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(153,27-153,52)
            (forall ((@x9 Term))
             (! (implies
               (HasType
                @x9
                (Prims.squash (PulseCore.InstantiatedSemantics.slprop_post_equiv a @x0 @x3 @x4)))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(153,29-153,33)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType @x10 Prims.unit)
                   ;; def=PulseCore.InstantiatedSemantics.fsti(107,8-107,46); use=Pulse.Lib.Core.fst(153,29-153,33)
                   (=
                    (PulseCore.InstantiatedSemantics.stt a @x0 @x1 @x3)
                    (PulseCore.InstantiatedSemantics.stt a @x0 @x2 @x4)))
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(153,29-153,33)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(153,29-153,33)
                   (ApplyTT @x7 @x10)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.conv_stt_div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Non_total_Tm_arrow_9c12ea1d64ed193aa0b548c84e1c8d38 (Term Term Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (pf: Prims.squash (p == q)).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (PulseCore.InstantiatedSemantics.slprop_equiv p q <==> p == q) ==> q == p
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rewrite_eq’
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
      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(186,4-186,21)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.unit)
          ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(186,4-186,21)
          (iff
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(186,4-186,21)
           (Valid
            ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(186,4-186,21)
            (PulseCore.InstantiatedSemantics.slprop_equiv @x0 @x1))
           ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(186,4-186,21)
           (= @x0 @x1)))
         ;; def=Pulse.Lib.Core.fst(184,15-184,18); use=Pulse.Lib.Core.fst(187,4-187,12)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fst(184,15-184,18); use=Pulse.Lib.Core.fst(187,4-187,12)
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

; QUERY ID: (Pulse.Lib.Core.rewrite_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id) (p: PulseCore.IndirectionTheorySep.slprop).
;   PulseCore.IndirectionTheorySep.timeless p ==> Pulse.Lib.Core.timeless p
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let loc’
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
   ;; def=Pulse.Lib.Core.fst(193,10-193,17); use=Pulse.Lib.Core.fst(193,10-193,17)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       ;; def=PulseCore.IndirectionTheorySep.fsti(241,33-241,43); use=Pulse.Lib.Core.fst(193,10-193,17)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fsti(241,33-241,43); use=Pulse.Lib.Core.fst(193,10-193,17)
        (PulseCore.IndirectionTheorySep.timeless @x1)))
      ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fst(193,10-193,17)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fst(193,10-193,17)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fst(193,10-193,17)
        (Pulse.Lib.Core.timeless @x1))))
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

; QUERY ID: (Pulse.Lib.Core.loc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.loc (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_slprop () Term)
(declare-fun PulseCore.IndirectionTheorySep.loc (Term) Term)
(declare-fun Tm_refine_4871a9f243c2b399e673c52f0c177140 () Term)
(declare-fun Tm_refine_871d4c483a400b90d0aaa19c61422280 () Term)
(declare-fun Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1 (Term) Term)
; Equation for Pulse.Lib.Core.loc
;;; Fact-ids: Name Pulse.Lib.Core.loc; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(193,4-193,7); use=Pulse.Lib.Core.fst(193,4-193,7)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.loc @x0) (PulseCore.IndirectionTheorySep.loc @x0))
    :pattern ((Pulse.Lib.Core.loc @x0))
    :qid equation_Pulse.Lib.Core.loc))
  :named equation_Pulse.Lib.Core.loc))
; Equation for Pulse.Lib.Core.timeless_slprop
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.timeless_slprop Tm_refine_871d4c483a400b90d0aaa19c61422280)
  :named equation_Pulse.Lib.Core.timeless_slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.timeless_slprop))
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
; haseq for Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc_dup_eq; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(243,26-243,57); use=PulseCore.IndirectionTheorySep.fsti(243,26-243,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1 @x0))))
    :qid haseqTm_refine_ae0a07dbdee2aa0f10c90d4c155825c1))
  :named haseqTm_refine_ae0a07dbdee2aa0f10c90d4c155825c1))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc_dup_eq; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(243,26-243,57); use=PulseCore.IndirectionTheorySep.fsti(243,26-243,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fsti(243,26-243,57); use=PulseCore.IndirectionTheorySep.fsti(243,26-243,57)
      (=
       (PulseCore.IndirectionTheorySep.star
        (PulseCore.IndirectionTheorySep.loc @x2)
        (PulseCore.IndirectionTheorySep.loc @x2))
       (PulseCore.IndirectionTheorySep.loc @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1 @x2)))
    :qid refinement_interpretation_Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1))
  :named refinement_interpretation_Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_refine_4871a9f243c2b399e673c52f0c177140
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_4871a9f243c2b399e673c52f0c177140))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_refine_871d4c483a400b90d0aaa19c61422280
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc_dup_eq; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(243,26-243,57); use=PulseCore.IndirectionTheorySep.fsti(243,26-243,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1))
  :named refinement_kinding_Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1))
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.timeless_slprop))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.loc l)
;           (PulseCore.IndirectionTheorySep.loc l) ==
;         PulseCore.IndirectionTheorySep.loc l)).
;     PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.loc l)
;       (PulseCore.IndirectionTheorySep.loc l) ==
;     PulseCore.IndirectionTheorySep.loc l ==>
;     Pulse.Lib.Core.loc l == Pulse.Lib.Core.loc l ** Pulse.Lib.Core.loc l
; Context: While encoding a query
; While typechecking the top-level declaration ‘let loc_dup’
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
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(195,16-195,70)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_refine_ae0a07dbdee2aa0f10c90d4c155825c1 @x0))
          ;; def=PulseCore.IndirectionTheorySep.fsti(243,26-243,57); use=Pulse.Lib.Core.fst(195,57-195,67)
          (=
           (PulseCore.IndirectionTheorySep.star
            (PulseCore.IndirectionTheorySep.loc @x0)
            (PulseCore.IndirectionTheorySep.loc @x0))
           (PulseCore.IndirectionTheorySep.loc @x0)))
         ;; def=Pulse.Lib.Core.fst(184,30-184,38); use=Pulse.Lib.Core.fst(195,52-195,70)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fst(184,30-184,38); use=Pulse.Lib.Core.fst(195,52-195,70)
          (=
           (Pulse.Lib.Core.loc @x0)
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x0) (Pulse.Lib.Core.loc @x0)))))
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

; QUERY ID: (Pulse.Lib.Core.loc_dup, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.on (Term Term) Term)
(declare-fun Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b (Term Term) Term)
; Equation for Pulse.Lib.Core.on
;;; Fact-ids: Name Pulse.Lib.Core.on; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(198,4-198,6); use=Pulse.Lib.Core.fst(198,4-198,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Core.on @x0 @x1) (PulseCore.IndirectionTheorySep.on @x0 @x1))
    :pattern ((Pulse.Lib.Core.on @x0 @x1))
    :qid equation_Pulse.Lib.Core.on))
  :named equation_Pulse.Lib.Core.on))
; haseq for Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc_on_eq; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(248,27-248,68); use=PulseCore.IndirectionTheorySep.fsti(248,27-248,68)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b @x0 @x1))))
    :qid haseqTm_refine_b03bd1b2164813d93ba07ef1bc31ee7b))
  :named haseqTm_refine_b03bd1b2164813d93ba07ef1bc31ee7b))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc_on_eq; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(248,27-248,68); use=PulseCore.IndirectionTheorySep.fsti(248,27-248,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fsti(248,27-248,68); use=PulseCore.IndirectionTheorySep.fsti(248,27-248,68)
      (=
       (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.loc @x2) @x3)
       (PulseCore.IndirectionTheorySep.star
        (PulseCore.IndirectionTheorySep.loc @x2)
        (PulseCore.IndirectionTheorySep.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b))
  :named refinement_interpretation_Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.loc_on_eq; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(248,27-248,68); use=PulseCore.IndirectionTheorySep.fsti(248,27-248,68)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b))
  :named refinement_kinding_Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id) (p: Pulse.Lib.Core.slprop).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.loc l) p ==
;         PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.loc l)
;           (PulseCore.IndirectionTheorySep.on l p))).
;     PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.loc l) p ==
;     PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.loc l)
;       (PulseCore.IndirectionTheorySep.on l p) ==>
;     Pulse.Lib.Core.loc l ** Pulse.Lib.Core.on l p == Pulse.Lib.Core.loc l ** p
; Context: While encoding a query
; While typechecking the top-level declaration ‘let on_elim’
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
      (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 Pulse.Lib.Core.slprop))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(200,19-200,80)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_refine_b03bd1b2164813d93ba07ef1bc31ee7b @x0 @x1))
          ;; def=PulseCore.IndirectionTheorySep.fsti(248,27-248,68); use=Pulse.Lib.Core.fst(200,66-200,75)
          (=
           (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.loc @x0) @x1)
           (PulseCore.IndirectionTheorySep.star
            (PulseCore.IndirectionTheorySep.loc @x0)
            (PulseCore.IndirectionTheorySep.on @x0 @x1))))
         ;; def=Pulse.Lib.Core.fst(184,30-184,38); use=Pulse.Lib.Core.fst(200,61-200,80)
         (or
          label_1
          ;; def=Pulse.Lib.Core.fst(184,30-184,38); use=Pulse.Lib.Core.fst(200,61-200,80)
          (=
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x0) (Pulse.Lib.Core.on @x0 @x1))
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x0) @x1))))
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

; QUERY ID: (Pulse.Lib.Core.on_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id) (p: Pulse.Lib.Core.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     Pulse.Lib.Core.timeless p /\
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Core.on l p) ==> p pure_result) ==>
;     PulseCore.IndirectionTheorySep.timeless p /\
;     (forall (any_result: Pulse.Lib.Core.slprop).
;         p == any_result ==>
;         (forall (any_result:
;             Prims.squash (PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.on
;                       l
;                       p)))
;             (any_result:
;             Prims.squash (PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.on
;                       l
;                       p))).
;             p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_on’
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
      (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 Pulse.Lib.Core.slprop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fst(202,22-202,41)
          (Valid
           ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fst(202,22-202,41)
           (Pulse.Lib.Core.timeless @x1))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(202,22-202,41)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fst(202,22-202,41)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fst(202,22-202,41)
               (Valid
                ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fst(202,22-202,41)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(202,22-202,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(202,22-202,41)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(202,22-202,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(202,22-202,41)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(202,22-202,41)
         (and
          ;; def=PulseCore.IndirectionTheorySep.fsti(249,31-249,41); use=Pulse.Lib.Core.fst(202,40-202,41)
          (or
           label_3
           ;; def=PulseCore.IndirectionTheorySep.fsti(249,31-249,41); use=Pulse.Lib.Core.fst(202,40-202,41)
           (Valid
            ;; def=PulseCore.IndirectionTheorySep.fsti(249,31-249,41); use=Pulse.Lib.Core.fst(202,40-202,41)
            (PulseCore.IndirectionTheorySep.timeless @x1)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(202,22-202,41)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Pulse.Lib.Core.slprop)
              ;; def=PulseCore.IndirectionTheorySep.fsti(249,19-249,20); use=Pulse.Lib.Core.fst(202,22-202,41)
              (= @x1 @x3))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(202,22-202,41)
             (forall ((@x4 Term))
              (! (implies
                (HasType
                 @x4
                 (Prims.squash
                  (PulseCore.IndirectionTheorySep.timeless
                   (PulseCore.IndirectionTheorySep.on @x0 @x1))))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(202,22-202,41)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType
                    @x5
                    (Prims.squash
                     (PulseCore.IndirectionTheorySep.timeless
                      (PulseCore.IndirectionTheorySep.on @x0 @x1))))
                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(202,22-202,41)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(202,22-202,41)
                    (ApplyTT @x2 @x5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.timeless_on, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.later_credit (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.later_credit (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.later_credit (Term) Term)
; Equation for Pulse.Lib.Core.later_credit
;;; Fact-ids: Name Pulse.Lib.Core.later_credit; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(216,4-216,16); use=Pulse.Lib.Core.fst(216,4-216,16)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.later_credit @x0) (PulseCore.InstantiatedSemantics.later_credit @x0))
    :pattern ((Pulse.Lib.Core.later_credit @x0))
    :qid equation_Pulse.Lib.Core.later_credit))
  :named equation_Pulse.Lib.Core.later_credit))
; Equation for PulseCore.InstantiatedSemantics.later_credit
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.later_credit; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(53,4-53,16); use=PulseCore.InstantiatedSemantics.fst(53,4-53,16)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.later_credit @x0)
     (PulseCore.IndirectionTheorySep.later_credit @x0))
    :pattern ((PulseCore.InstantiatedSemantics.later_credit @x0))
    :qid equation_PulseCore.InstantiatedSemantics.later_credit))
  :named equation_PulseCore.InstantiatedSemantics.later_credit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.later_credit; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(216,4-216,16); use=Pulse.Lib.Core.fst(216,4-216,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (Pulse.Lib.Core.later_credit @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.later_credit @x0))
    :qid typing_Pulse.Lib.Core.later_credit))
  :named typing_Pulse.Lib.Core.later_credit))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_credit; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(191,4-191,16); use=PulseCore.IndirectionTheorySep.fsti(191,4-191,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType
      (PulseCore.IndirectionTheorySep.later_credit @x0)
      PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.later_credit @x0))
    :qid typing_PulseCore.IndirectionTheorySep.later_credit))
  :named typing_PulseCore.IndirectionTheorySep.later_credit))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.later_credit; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(53,4-53,16); use=PulseCore.InstantiatedSemantics.fst(53,4-53,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType
      (PulseCore.InstantiatedSemantics.later_credit @x0)
      PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.later_credit @x0))
    :qid typing_PulseCore.InstantiatedSemantics.later_credit))
  :named typing_PulseCore.InstantiatedSemantics.later_credit))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (amt: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Core.later_credit amt) ==> p pure_result) ==>
;     (forall (b:
;         Prims.squash (PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.later_credit
;                   amt)))
;         (any_result:
;         Prims.squash (PulseCore.IndirectionTheorySep.timeless (PulseCore.IndirectionTheorySep.later_credit
;                   amt))).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_later_credit’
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
      (HasType @x0 Prims.nat)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(218,32-218,61)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(576,8-576,37); use=Pulse.Lib.Core.fst(218,32-218,61)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(576,8-576,37); use=Pulse.Lib.Core.fst(218,32-218,61)
               (Valid
                ;; def=Pulse.Lib.Core.fsti(576,8-576,37); use=Pulse.Lib.Core.fst(218,32-218,61)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Core.later_credit @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(218,32-218,61)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(218,32-218,61)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(218,32-218,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(218,32-218,61)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(218,32-218,61)
         (forall ((@x2 Term))
          (! (implies
            (HasType
             @x2
             (Prims.squash
              (PulseCore.IndirectionTheorySep.timeless
               (PulseCore.IndirectionTheorySep.later_credit @x0))))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(218,32-218,61)
            (forall ((@x3 Term))
             (! (implies
               (HasType
                @x3
                (Prims.squash
                 (PulseCore.IndirectionTheorySep.timeless
                  (PulseCore.IndirectionTheorySep.later_credit @x0))))
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(218,32-218,61)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Core.fst(218,32-218,61)
                (ApplyTT @x1 @x3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Core.timeless_later_credit, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.Core.timeless_later_credit
;;; Fact-ids: Name Pulse.Lib.Core.timeless_later_credit; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     ;; def=Pulse.Lib.Core.fsti(576,8-576,37); use=Pulse.Lib.Core.fst(218,4-218,25)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(576,8-576,37); use=Pulse.Lib.Core.fst(218,4-218,25)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.later_credit @x0))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.later_credit @x0)))
    :qid lemma_Pulse.Lib.Core.timeless_later_credit))
  :named lemma_Pulse.Lib.Core.timeless_later_credit))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.later_credit 0 == Pulse.Lib.Core.emp ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         PulseCore.InstantiatedSemantics.later_credit 0 == PulseCore.InstantiatedSemantics.emp ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let later_credit_zero’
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
      (HasType @x0 Prims.unit)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(219,26-219,78)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(580,8-580,31); use=Pulse.Lib.Core.fst(219,26-219,78)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(580,8-580,31); use=Pulse.Lib.Core.fst(219,26-219,78)
               (= (Pulse.Lib.Core.later_credit (BoxInt 0)) (Pulse.Lib.Core.emp Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(219,26-219,78)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(219,26-219,78)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(219,26-219,78)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(219,26-219,78)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(219,26-219,78)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=PulseCore.InstantiatedSemantics.fsti(35,33-35,56); use=Pulse.Lib.Core.fst(219,58-219,75)
             (=
              (PulseCore.InstantiatedSemantics.later_credit (BoxInt 0))
              (PulseCore.InstantiatedSemantics.emp Dummy_value)))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(219,26-219,78)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(219,26-219,78)
             (ApplyTT @x1 @x2)))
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

; QUERY ID: (Pulse.Lib.Core.later_credit_zero, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Addition (Term Term) Term)
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Prims.nat) (b: Prims.nat) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) a + b >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.Lib.Core.later_credit_add’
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
   ;; def=Pulse.Lib.Core.fsti(582,0-583,66); use=Pulse.Lib.Core.fsti(582,0-583,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fsti(583,22-583,29)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fsti(583,22-583,29)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.Core.later_credit_add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.nat) (b: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.later_credit (a + b) ==
;         Pulse.Lib.Core.later_credit a ** Pulse.Lib.Core.later_credit b ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         PulseCore.InstantiatedSemantics.later_credit (a + b) ==
;         PulseCore.InstantiatedSemantics.later_credit a **
;         PulseCore.InstantiatedSemantics.later_credit b ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let later_credit_add’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(220,27-220,79)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.Core.fsti(583,8-583,66); use=Pulse.Lib.Core.fst(220,27-220,79)
              (or
               label_2
               ;; def=Pulse.Lib.Core.fsti(583,8-583,66); use=Pulse.Lib.Core.fst(220,27-220,79)
               (=
                (Pulse.Lib.Core.later_credit (Prims.op_Addition @x0 @x1))
                (Pulse.Lib.Core.op_Star_Star
                 (Pulse.Lib.Core.later_credit @x0)
                 (Pulse.Lib.Core.later_credit @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(220,27-220,79)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(220,27-220,79)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(220,27-220,79)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(220,27-220,79)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(220,27-220,79)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=PulseCore.InstantiatedSemantics.fsti(33,8-33,66); use=Pulse.Lib.Core.fst(220,59-220,75)
             (=
              (PulseCore.InstantiatedSemantics.later_credit (Prims.op_Addition @x0 @x1))
              (PulseCore.InstantiatedSemantics.op_Star_Star
               (PulseCore.InstantiatedSemantics.later_credit @x0)
               (PulseCore.InstantiatedSemantics.later_credit @x1))))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(220,27-220,79)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Core.fst(220,27-220,79)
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

; QUERY ID: (Pulse.Lib.Core.later_credit_add, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.frame (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede (Term Universe Term Term) Term)
; Imprecise function encoding
(declare-fun Tm_abs_PulseCore.InstantiatedSemantics_223 (Term Term Term Term Term) Term)
; _: Prims.unit -> PulseCore.IndirectionTheorySep.slprop
(declare-fun Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb () Term)
; _: unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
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
; interpretation_Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.fork; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(76,19-119,25); use=PulseCore.InstantiatedSemantics.fst(136,4-136,8)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb)
     (and
      ;; def=PulseCore.InstantiatedSemantics.fsti(76,19-119,25); use=PulseCore.InstantiatedSemantics.fst(136,4-136,8)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.unit)
         (HasType (ApplyTT @x0 @x1) PulseCore.IndirectionTheorySep.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb))
    :qid PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb))
  :named PulseCore.InstantiatedSemantics_interpretation_Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb))
; Equation for PulseCore.InstantiatedSemantics.frame
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.frame; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(103,4-103,9); use=PulseCore.InstantiatedSemantics.fst(103,4-103,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.frame @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_abs_PulseCore.InstantiatedSemantics_223 @x1 @x2 @x3 @x4 @x5))
    :pattern ((PulseCore.InstantiatedSemantics.frame @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.InstantiatedSemantics.frame))
  :named equation_PulseCore.InstantiatedSemantics.frame))
; interpretation_Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.frame; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(94,33-94,48); use=PulseCore.InstantiatedSemantics.fst(103,4-103,9)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede @x1 @u2 @x3 @x4) @x0)
     (PulseCore.InstantiatedSemantics.op_Star_Star (ApplyTT @x3 @x0) @x4))
    :pattern ((ApplyTT (Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede))
  :named interpretation_Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede))
; kinding_Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.fork; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb))
; kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.rewrite_eq; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.frame; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(103,4-103,9); use=PulseCore.InstantiatedSemantics.fst(103,4-103,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x3 (Tm_arrow_ec3e994bdc546940e36859549984c665 @x1 @u0))
      (HasType @x4 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x5 (PulseCore.InstantiatedSemantics.stt @u0 @x1 @x2 @x3)))
     (HasType
      (PulseCore.InstantiatedSemantics.frame @u0 @x1 @x2 @x3 @x4 @x5)
      (PulseCore.InstantiatedSemantics.stt
       @u0
       @x1
       (PulseCore.InstantiatedSemantics.op_Star_Star @x2 @x4)
       (Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede @x1 @u0 @x3 @x4))))
    :pattern ((PulseCore.InstantiatedSemantics.frame @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.InstantiatedSemantics.frame))
  :named typing_PulseCore.InstantiatedSemantics.frame))
; typing_Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.frame; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(94,33-94,48); use=PulseCore.InstantiatedSemantics.fst(103,4-103,9)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede @x0 @u1 @x2 @x3)
     (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 @u1))
    :pattern ((Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede))
  :named typing_Tm_abs_385d27a212d6e8a82a8d3a70f6ec3ede))
(push) ;; push{1
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_0 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_0 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0))
(declare-fun Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(223,2-230,66)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(223,2-230,66)
      ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(223,2-230,66)
      (Valid
       ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(223,2-230,66)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_bb4e1c9af0265270f8e7a5f250f730e2_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
    :qid refinement_interpretation_Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
  :named refinement_interpretation_Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
; haseq for Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
(declare-fun Pulse.Lib.Core.later_credit_buy (Term) Term)


(declare-fun Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee (Term) Term)
; typing_Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(587,24-587,40); use=Pulse.Lib.Core.fst(222,8-222,24)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee @x0)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee @x0))
    :qid typing_Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee))
  :named typing_Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee))
; interpretation_Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(587,24-587,40); use=Pulse.Lib.Core.fst(222,8-222,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee @x1) @x0)
     (Pulse.Lib.Core.later_credit @x1))
    :pattern ((ApplyTT (Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee @x1) @x0))
    :qid interpretation_Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee))
  :named interpretation_Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee))
; amt: nat{amt << n}   -> fn        requires emp        ensures later_credit amt
(declare-fun Tm_arrow_712e4cf5305c069851123378dffd72dd () Term)
; kinding_Tm_arrow_712e4cf5305c069851123378dffd72dd
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_712e4cf5305c069851123378dffd72dd (Tm_type U_zero))
  :named kinding_Tm_arrow_712e4cf5305c069851123378dffd72dd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(222,8-230,66)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_712e4cf5305c069851123378dffd72dd)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_712e4cf5305c069851123378dffd72dd))
    :qid Pulse.Lib.Core_pre_typing_Tm_arrow_712e4cf5305c069851123378dffd72dd))
  :named Pulse.Lib.Core_pre_typing_Tm_arrow_712e4cf5305c069851123378dffd72dd))
; interpretation_Tm_arrow_712e4cf5305c069851123378dffd72dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(222,8-230,66)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_712e4cf5305c069851123378dffd72dd)
     (and
      ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(222,8-230,66)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa)
         (HasType
          (ApplyTT @x0 @x1)
          (Pulse.Lib.Core.stt
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp Dummy_value)
           (Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee @x1))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_712e4cf5305c069851123378dffd72dd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_712e4cf5305c069851123378dffd72dd))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_712e4cf5305c069851123378dffd72dd))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_712e4cf5305c069851123378dffd72dd))
(declare-fun Pulse.Lib.Core.later_credit_buy@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(222,8-222,24); use=Pulse.Lib.Core.fst(222,8-222,24)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Core.later_credit_buy@tok @x0) (Pulse.Lib.Core.later_credit_buy @x0))
    :pattern ((ApplyTT Pulse.Lib.Core.later_credit_buy@tok @x0))
    :qid token_correspondence_Pulse.Lib.Core.later_credit_buy))
  :named token_correspondence_Pulse.Lib.Core.later_credit_buy))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(222,8-222,24); use=Pulse.Lib.Core.fst(222,8-222,24)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.Core.later_credit_buy@tok Tm_arrow_712e4cf5305c069851123378dffd72dd))
     ;; def=Pulse.Lib.Core.fst(222,8-222,24); use=Pulse.Lib.Core.fst(222,8-222,24)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.Core.later_credit_buy@tok @x1) (Pulse.Lib.Core.later_credit_buy @x1))
       :pattern ((Pulse.Lib.Core.later_credit_buy @x1))
       :qid function_token_typing_Pulse.Lib.Core.later_credit_buy.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Core.later_credit_buy@tok))
    :qid function_token_typing_Pulse.Lib.Core.later_credit_buy))
  :named function_token_typing_Pulse.Lib.Core.later_credit_buy))


; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(222,8-222,24); use=Pulse.Lib.Core.fst(222,8-222,24)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa)
     (HasType
      (Pulse.Lib.Core.later_credit_buy @x0)
      (Pulse.Lib.Core.stt
       U_zero
       Prims.unit
       (Pulse.Lib.Core.emp Dummy_value)
       (Tm_abs_a790fb8822ef6ee4aeff7633d27f66ee @x0))))
    :pattern ((Pulse.Lib.Core.later_credit_buy @x0))
    :qid typing_Pulse.Lib.Core.later_credit_buy))
  :named typing_Pulse.Lib.Core.later_credit_buy))
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_35337a5ed6940496719369945560b5f2 () Term)
; typing_Tm_abs_35337a5ed6940496719369945560b5f2
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_35337a5ed6940496719369945560b5f2 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
  :named typing_Tm_abs_35337a5ed6940496719369945560b5f2))
; interpretation_Tm_abs_35337a5ed6940496719369945560b5f2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(587,24-587,40); use=Pulse.Lib.Core.fst(223,2-230,66)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_35337a5ed6940496719369945560b5f2 @x0)
     (Pulse.Lib.Core.later_credit x_bb4e1c9af0265270f8e7a5f250f730e2_0))
    :pattern ((ApplyTT Tm_abs_35337a5ed6940496719369945560b5f2 @x0))
    :qid interpretation_Tm_abs_35337a5ed6940496719369945560b5f2))
  :named interpretation_Tm_abs_35337a5ed6940496719369945560b5f2))












(declare-fun Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5 () Term)
; typing_Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
  :named typing_Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5))
; interpretation_Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(587,24-587,40); use=Pulse.Lib.Core.fst(227,6-230,66)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5 @x0)
     (Pulse.Lib.Core.later_credit
      (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
    :pattern ((ApplyTT Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5 @x0))
    :qid interpretation_Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5))
  :named interpretation_Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5))

(declare-fun Tm_abs_8bff45d4e4a53da9431f632e384d835a () Term)
; typing_Tm_abs_8bff45d4e4a53da9431f632e384d835a
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_8bff45d4e4a53da9431f632e384d835a Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb)
  :named typing_Tm_abs_8bff45d4e4a53da9431f632e384d835a))
; interpretation_Tm_abs_8bff45d4e4a53da9431f632e384d835a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(94,33-94,48); use=Pulse.Lib.Core.fst(227,6-230,66)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_8bff45d4e4a53da9431f632e384d835a @x0)
     (PulseCore.InstantiatedSemantics.op_Star_Star
      (Pulse.Lib.Core.later_credit
       (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
      (Pulse.Lib.Core.later_credit (BoxInt 1))))
    :pattern ((ApplyTT Tm_abs_8bff45d4e4a53da9431f632e384d835a @x0))
    :qid interpretation_Tm_abs_8bff45d4e4a53da9431f632e384d835a))
  :named interpretation_Tm_abs_8bff45d4e4a53da9431f632e384d835a))







(declare-fun Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec () Term)
; typing_Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb)
  :named typing_Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec))
; interpretation_Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(587,24-587,40); use=Pulse.Lib.Core.fst(228,101-228,117)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec @x0)
     (Pulse.Lib.Core.later_credit
      (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
    :pattern ((ApplyTT Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec @x0))
    :qid interpretation_Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec))
  :named interpretation_Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec))



(declare-fun Tm_abs_456131ab12d8d2b20239e0a253c4dc9a () Term)
; typing_Tm_abs_456131ab12d8d2b20239e0a253c4dc9a
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_456131ab12d8d2b20239e0a253c4dc9a Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
  :named typing_Tm_abs_456131ab12d8d2b20239e0a253c4dc9a))
; interpretation_Tm_abs_456131ab12d8d2b20239e0a253c4dc9a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fsti(94,33-94,48); use=Pulse.Lib.Core.fst(228,77-228,82)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_456131ab12d8d2b20239e0a253c4dc9a @x0)
     (PulseCore.InstantiatedSemantics.op_Star_Star
      (Pulse.Lib.Core.later_credit
       (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
      (Pulse.Lib.Core.later_credit (BoxInt 1))))
    :pattern ((ApplyTT Tm_abs_456131ab12d8d2b20239e0a253c4dc9a @x0))
    :qid interpretation_Tm_abs_456131ab12d8d2b20239e0a253c4dc9a))
  :named interpretation_Tm_abs_456131ab12d8d2b20239e0a253c4dc9a))


; Encoding query formula : forall (k:
;   Prims.pure_post fn
;                     requires Pulse.Lib.Core.emp
;                     ensures Pulse.Lib.Core.later_credit n).
;   (forall (x:
;       fn
;         requires Pulse.Lib.Core.emp
;         ensures Pulse.Lib.Core.later_credit n).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (n = 0 == true ==>
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.later_credit 0 == Pulse.Lib.Core.emp ==>
;         fn
;           requires Pulse.Lib.Core.later_credit n
;           ensures Pulse.Lib.Core.later_credit n ==
;         fn
;           requires Pulse.Lib.Core.emp
;           ensures Pulse.Lib.Core.later_credit n)) /\
;   (~(n = 0 = true) ==>
;     (forall (b: Prims.bool).
;         n = 0 == b ==>
;         (forall (_: Prims.unit).
;             (* - Could not prove post-condition *)
;             forall (b:
;               Prims.squash (Pulse.Lib.Core.slprop_equiv (Pulse.Lib.Core.emp **
;                       Pulse.Lib.Core.later_credit 1)
;                     (Pulse.Lib.Core.later_credit 1)))
;               (any_result:
;               Prims.squash (Pulse.Lib.Core.slprop_equiv (Pulse.Lib.Core.emp **
;                       Pulse.Lib.Core.later_credit 1)
;                     (Pulse.Lib.Core.later_credit 1)))
;               (pure_result: Prims.unit).
;               (PulseCore.InstantiatedSemantics.slprop_equiv (Pulse.Lib.Core.emp **
;                     Pulse.Lib.Core.later_credit 1)
;                   (Pulse.Lib.Core.later_credit 1) <==>
;                 Pulse.Lib.Core.emp ** Pulse.Lib.Core.later_credit 1 == Pulse.Lib.Core.later_credit 1
;               ) ==>
;               fn
;                 requires Pulse.Lib.Core.emp ** Pulse.Lib.Core.later_credit 1
;                 ensures Pulse.Lib.Core.later_credit n ==
;               fn
;                 requires PulseCore.InstantiatedSemantics.later_credit 1
;                 ensures Pulse.Lib.Core.later_credit n /\
;               (forall (any_result: Prims.unit).
;                   (forall (x: Prims.unit). (* - Could not prove post-condition *) n - 1 >= 0) /\
;                   (forall (any_result: (_: Prims.unit -> Pulse.Lib.Core.slprop)).
;                       (fun _ -> Pulse.Lib.Core.later_credit (n - 1) ** Pulse.Lib.Core.later_credit 1
;                       ) ==
;                       any_result ==>
;                       (forall (_: Prims.unit). (* - Could not prove post-condition *) n - 1 >= 0) /\
;                       (forall (any_result: (_: Prims.unit -> PulseCore.IndirectionTheorySep.slprop))
;                         .
;                           (fun _ -> Pulse.Lib.Core.later_credit (n - 1)) == any_result ==>
;                           n - 1 >= 0 /\ n - 1 << n /\
;                           (forall (return_val: amt: Prims.nat{amt << n}).
;                               return_val == n - 1 ==>
;                               (forall (any_result:
;                                   fn
;                                     requires Pulse.Lib.Core.emp
;                                     ensures Pulse.Lib.Core.later_credit (n - 1)).
;                                   Pulse.Lib.Core.later_credit_buy (n - 1) == any_result ==>
;                                   (forall (any_result:
;                                       PulseCore.InstantiatedSemantics.stt Prims.unit
;                                         (Pulse.Lib.Core.emp ** Pulse.Lib.Core.later_credit 1)
;                                         (fun _ ->
;                                             Pulse.Lib.Core.later_credit (n - 1) **
;                                             Pulse.Lib.Core.later_credit 1)).
;                                       PulseCore.InstantiatedSemantics.frame (Pulse.Lib.Core.later_credit
;                                             1)
;                                         (Pulse.Lib.Core.later_credit_buy (n - 1)) ==
;                                       any_result ==>
;                                       (forall (_: Prims.unit).
;                                           (* - Could not prove post-condition *)
;                                           n - 1 >= 0 /\
;                                           (forall (return_val: Prims.nat).
;                                               return_val == n - 1 ==>
;                                               (forall (pure_result: Prims.unit).
;                                                   Pulse.Lib.Core.later_credit (n - 1 + 1) ==
;                                                   Pulse.Lib.Core.later_credit (n - 1) **
;                                                   Pulse.Lib.Core.later_credit 1 ==>
;                                                   n - 1 >= 0 /\
;                                                   (forall (return_val: Prims.nat).
;                                                       return_val == n - 1 ==>
;                                                       (forall (any_result: Pulse.Lib.Core.slprop).
;                                                           Pulse.Lib.Core.later_credit (n - 1) ==
;                                                           any_result ==>
;                                                           (forall (any_result:
;                                                               PulseCore.IndirectionTheorySep.slprop)
;                                                             .
;                                                               Pulse.Lib.Core.later_credit (n - 1) **
;                                                               Pulse.Lib.Core.later_credit 1 ==
;                                                               any_result ==>
;                                                               (forall (any_result: Type0).
;                                                                   fn
;                                                                     requires
;                                                                       Pulse.Lib.Core.later_credit (n -
;                                                                           1) **
;                                                                       Pulse.Lib.Core.later_credit 1
;                                                                     ensures
;                                                                       Pulse.Lib.Core.later_credit n ==
;                                                                   any_result ==>
;                                                                   fn
;                                                                     requires
;                                                                       Pulse.Lib.Core.later_credit n
;                                                                     ensures
;                                                                       Pulse.Lib.Core.later_credit n ==
;                                                                   fn
;                                                                     requires
;                                                                       Pulse.Lib.Core.later_credit (n -
;                                                                           1) **
;                                                                       Pulse.Lib.Core.later_credit 1
;                                                                     ensures
;                                                                       Pulse.Lib.Core.later_credit n)
;                                                           )))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec later_credit_buy’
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
         U_zero
         (Pulse.Lib.Core.stt
          U_zero
          Prims.unit
          (Pulse.Lib.Core.emp Dummy_value)
          Tm_abs_35337a5ed6940496719369945560b5f2)))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Core.fst(223,2-230,66)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Core.fst(223,2-230,66)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Core.fst(223,2-230,66)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Core.fst(223,2-230,66)
      (and
       (implies
        ;; def=Pulse.Lib.Core.fst(223,5-223,10); use=Pulse.Lib.Core.fst(223,5-223,10)
        (=
         (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0))
         (BoxBool true))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(224,5-224,22)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.unit)
            ;; def=Pulse.Lib.Core.fsti(580,8-580,31); use=Pulse.Lib.Core.fst(224,5-224,22)
            (= (Pulse.Lib.Core.later_credit (BoxInt 0)) (Pulse.Lib.Core.emp Dummy_value)))
           ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.Lib.Core.fst(224,37-224,39)
           (or
            label_1
            ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.Lib.Core.fst(224,37-224,39)
            (=
             (Pulse.Lib.Core.stt
              U_zero
              Prims.unit
              (Pulse.Lib.Core.later_credit x_bb4e1c9af0265270f8e7a5f250f730e2_0)
              Tm_abs_35337a5ed6940496719369945560b5f2)
             (Pulse.Lib.Core.stt
              U_zero
              Prims.unit
              (Pulse.Lib.Core.emp Dummy_value)
              Tm_abs_35337a5ed6940496719369945560b5f2))))
          :qid @query.2)))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Core.fst(223,2-230,66)
        (not
         ;; def=Pulse.Lib.Core.fst(223,5-223,10); use=Pulse.Lib.Core.fst(223,5-223,10)
         (=
          (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0))
          (BoxBool true)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(223,2-230,66)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.bool)
            ;; def=Pulse.Lib.Core.fst(223,5-230,66); use=Pulse.Lib.Core.fst(223,5-230,66)
            (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0)) @x1))
           ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(223,2-230,66)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(227,6-230,66)
              (forall ((@x3 Term))
               (! (implies
                 (HasType
                  @x3
                  (Prims.squash
                   (Pulse.Lib.Core.slprop_equiv
                    (Pulse.Lib.Core.op_Star_Star
                     (Pulse.Lib.Core.emp Dummy_value)
                     (Pulse.Lib.Core.later_credit (BoxInt 1)))
                    (Pulse.Lib.Core.later_credit (BoxInt 1)))))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(227,6-230,66)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType
                     @x4
                     (Prims.squash
                      (Pulse.Lib.Core.slprop_equiv
                       (Pulse.Lib.Core.op_Star_Star
                        (Pulse.Lib.Core.emp Dummy_value)
                        (Pulse.Lib.Core.later_credit (BoxInt 1)))
                       (Pulse.Lib.Core.later_credit (BoxInt 1)))))
                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(227,42-227,59)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.unit)
                        ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=Pulse.Lib.Core.fst(227,42-227,59)
                        (iff
                         ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(227,42-227,59)
                         (Valid
                          ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=Pulse.Lib.Core.fst(227,42-227,59)
                          (PulseCore.InstantiatedSemantics.slprop_equiv
                           (Pulse.Lib.Core.op_Star_Star
                            (Pulse.Lib.Core.emp Dummy_value)
                            (Pulse.Lib.Core.later_credit (BoxInt 1)))
                           (Pulse.Lib.Core.later_credit (BoxInt 1))))
                         ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=Pulse.Lib.Core.fst(227,42-227,59)
                         (=
                          (Pulse.Lib.Core.op_Star_Star
                           (Pulse.Lib.Core.emp Dummy_value)
                           (Pulse.Lib.Core.later_credit (BoxInt 1)))
                          (Pulse.Lib.Core.later_credit (BoxInt 1)))))
                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(227,6-230,66)
                       (and
                        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.Lib.Core.fst(228,16-228,18)
                        (or
                         label_2
                         ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.Lib.Core.fst(228,16-228,18)
                         (=
                          (Pulse.Lib.Core.stt
                           U_zero
                           Prims.unit
                           (PulseCore.InstantiatedSemantics.op_Star_Star
                            (Pulse.Lib.Core.emp Dummy_value)
                            (Pulse.Lib.Core.later_credit (BoxInt 1)))
                           Tm_abs_35337a5ed6940496719369945560b5f2)
                          (Pulse.Lib.Core.stt
                           U_zero
                           Prims.unit
                           (PulseCore.InstantiatedSemantics.later_credit (BoxInt 1))
                           Tm_abs_35337a5ed6940496719369945560b5f2)))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(227,6-230,66)
                        (forall ((@x6 Term))
                         (! (implies
                           (HasType @x6 Prims.unit)
                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(227,6-230,66)
                           (and
                            ;; def=Pulse.Lib.Core.fst(227,6-230,66); use=Pulse.Lib.Core.fst(227,6-230,66)
                            (forall ((@x7 Term))
                             (! (implies
                               (HasType @x7 Prims.unit)
                               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(228,77-228,82)
                               (or
                                label_3
                                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(228,77-228,82)
                                (>=
                                 (BoxInt_proj_0
                                  (Prims.op_Subtraction
                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                   (BoxInt 1)))
                                 (BoxInt_proj_0 (BoxInt 0)))))
                              :qid @query.9))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(227,6-230,66)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
                                ;; def=Pulse.Lib.Core.fsti(230,19-230,24); use=Pulse.Lib.Core.fst(227,6-230,66)
                                (= Tm_abs_456131ab12d8d2b20239e0a253c4dc9a @x7))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(227,6-230,66)
                               (and
                                ;; def=Pulse.Lib.Core.fst(227,6-230,66); use=Pulse.Lib.Core.fst(227,6-230,66)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType @x8 Prims.unit)
                                   ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(228,101-228,117)
                                   (or
                                    label_4
                                    ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(228,101-228,117)
                                    (>=
                                     (BoxInt_proj_0
                                      (Prims.op_Subtraction
                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                       (BoxInt 1)))
                                     (BoxInt_proj_0 (BoxInt 0)))))
                                  :qid @query.11))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(227,6-230,66)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType @x8 Tm_arrow_89102ed8d6d7e10f483ad755bcc803eb)
                                    ;; def=PulseCore.InstantiatedSemantics.fsti(91,18-91,22); use=Pulse.Lib.Core.fst(227,6-230,66)
                                    (= Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec @x8))
                                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(227,6-230,66)
                                   (and
                                    ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(228,118-228,123)
                                    (or
                                     label_5
                                     ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(228,118-228,123)
                                     (>=
                                      (BoxInt_proj_0
                                       (Prims.op_Subtraction
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                        (BoxInt 1)))
                                      (BoxInt_proj_0 (BoxInt 0))))
                                    ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(228,118-228,123)
                                    (or
                                     label_6
                                     ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(228,118-228,123)
                                     (Valid
                                      ;; def=Pulse.Lib.Core.fst(223,2-230,66); use=Pulse.Lib.Core.fst(228,118-228,123)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       Prims.nat
                                       Prims.nat
                                       (Prims.op_Subtraction
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                        (BoxInt 1))
                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
                                    ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Core.fst(227,6-230,66)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa)
                                        ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Core.fst(227,6-230,66)
                                        (=
                                         @x9
                                         (Prims.op_Subtraction
                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                          (BoxInt 1))))
                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(227,6-230,66)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x10
                                            (Pulse.Lib.Core.stt
                                             U_zero
                                             Prims.unit
                                             (Pulse.Lib.Core.emp Dummy_value)
                                             Tm_abs_2a2a3f9fbd22a39b821ce384fb92ecd5))
                                           ;; def=PulseCore.InstantiatedSemantics.fsti(93,3-93,4); use=Pulse.Lib.Core.fst(227,6-230,66)
                                           (=
                                            (Pulse.Lib.Core.later_credit_buy
                                             (Prims.op_Subtraction
                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                              (BoxInt 1)))
                                            @x10))
                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(227,6-230,66)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x11
                                               (PulseCore.InstantiatedSemantics.stt
                                                U_zero
                                                Prims.unit
                                                (PulseCore.InstantiatedSemantics.op_Star_Star
                                                 (Pulse.Lib.Core.emp Dummy_value)
                                                 (Pulse.Lib.Core.later_credit (BoxInt 1)))
                                                Tm_abs_8bff45d4e4a53da9431f632e384d835a))
                                              ;; def=Pulse.Lib.Core.fsti(231,3-231,5); use=Pulse.Lib.Core.fst(227,6-230,66)
                                              (=
                                               (PulseCore.InstantiatedSemantics.frame
                                                U_zero
                                                Prims.unit
                                                (Pulse.Lib.Core.emp Dummy_value)
                                                Tm_abs_f8fe2fb8eb4809c2415f06818e9c30ec
                                                (Pulse.Lib.Core.later_credit (BoxInt 1))
                                                (Pulse.Lib.Core.later_credit_buy
                                                 (Prims.op_Subtraction
                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                  (BoxInt 1))))
                                               @x11))
                                             ;; def=Pulse.Lib.Core.fst(227,6-230,66); use=Pulse.Lib.Core.fst(227,6-230,66)
                                             (forall ((@x12 Term))
                                              (! (implies
                                                (HasType @x12 Prims.unit)
                                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                (and
                                                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(229,25-229,30)
                                                 (or
                                                  label_7
                                                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(229,25-229,30)
                                                  (>=
                                                   (BoxInt_proj_0
                                                    (Prims.op_Subtraction
                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                     (BoxInt 1)))
                                                   (BoxInt_proj_0 (BoxInt 0))))
                                                 ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                 (forall ((@x13 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x13 Prims.nat)
                                                     ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                     (=
                                                      @x13
                                                      (Prims.op_Subtraction
                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                       (BoxInt 1))))
                                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(229,8-229,24)
                                                    (forall ((@x14 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x14 Prims.unit)
                                                        ;; def=Pulse.Lib.Core.fsti(583,8-583,66); use=Pulse.Lib.Core.fst(229,8-229,24)
                                                        (=
                                                         (Pulse.Lib.Core.later_credit
                                                          (Prims.op_Addition
                                                           (Prims.op_Subtraction
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (BoxInt 1))
                                                           (BoxInt 1)))
                                                         (Pulse.Lib.Core.op_Star_Star
                                                          (Pulse.Lib.Core.later_credit
                                                           (Prims.op_Subtraction
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (BoxInt 1)))
                                                          (Pulse.Lib.Core.later_credit (BoxInt 1)))))
                                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                       (and
                                                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(228,22-228,30)
                                                        (or
                                                         label_8
                                                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                         (>=
                                                          (BoxInt_proj_0
                                                           (Prims.op_Subtraction
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (BoxInt 1)))
                                                          (BoxInt_proj_0 (BoxInt 0))))
                                                        ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                        (forall ((@x15 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x15 Prims.nat)
                                                            ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                            (=
                                                             @x15
                                                             (Prims.op_Subtraction
                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                              (BoxInt 1))))
                                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                           (forall ((@x16 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x16 Pulse.Lib.Core.slprop)
                                                               ;; def=PulseCore.InstantiatedSemantics.fsti(25,12-25,13); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                               (=
                                                                (Pulse.Lib.Core.later_credit
                                                                 (Prims.op_Subtraction
                                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                  (BoxInt 1)))
                                                                @x16))
                                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                              (forall ((@x17 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x17
                                                                   PulseCore.IndirectionTheorySep.slprop)
                                                                  ;; def=Pulse.Lib.Core.fsti(220,22-220,25); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                                  (=
                                                                   (PulseCore.InstantiatedSemantics.op_Star_Star
                                                                    (Pulse.Lib.Core.later_credit
                                                                     (Prims.op_Subtraction
                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                      (BoxInt 1)))
                                                                    (Pulse.Lib.Core.later_credit
                                                                     (BoxInt 1)))
                                                                   @x17))
                                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                                 (forall ((@x18 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType @x18 (Tm_type U_zero))
                                                                     ;; def=FStar.Pervasives.fsti(645,26-645,27); use=Pulse.Lib.Core.fst(229,8-230,66)
                                                                     (=
                                                                      (Pulse.Lib.Core.stt
                                                                       U_zero
                                                                       Prims.unit
                                                                       (PulseCore.InstantiatedSemantics.op_Star_Star
                                                                        (Pulse.Lib.Core.later_credit
                                                                         (Prims.op_Subtraction
                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                          (BoxInt 1)))
                                                                        (Pulse.Lib.Core.later_credit
                                                                         (BoxInt 1)))
                                                                       Tm_abs_35337a5ed6940496719369945560b5f2)
                                                                      @x18))
                                                                    ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.Lib.Core.fst(230,18-230,20)
                                                                    (or
                                                                     label_9
                                                                     ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.Lib.Core.fst(230,18-230,20)
                                                                     (=
                                                                      (Pulse.Lib.Core.stt
                                                                       U_zero
                                                                       Prims.unit
                                                                       (Pulse.Lib.Core.later_credit
                                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                       Tm_abs_35337a5ed6940496719369945560b5f2)
                                                                      (Pulse.Lib.Core.stt
                                                                       U_zero
                                                                       Prims.unit
                                                                       (PulseCore.InstantiatedSemantics.op_Star_Star
                                                                        (Pulse.Lib.Core.later_credit
                                                                         (Prims.op_Subtraction
                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                          (BoxInt 1)))
                                                                        (Pulse.Lib.Core.later_credit
                                                                         (BoxInt 1)))
                                                                       Tm_abs_35337a5ed6940496719369945560b5f2))))
                                                                   :qid @query.22)))
                                                                :qid @query.21)))
                                                             :qid @query.20)))
                                                          :qid @query.19))))
                                                      :qid @query.18)))
                                                   :qid @query.17))))
                                               :qid @query.16)))
                                            :qid @query.15)))
                                         :qid @query.14)))
                                      :qid @query.13))))
                                  :qid @query.12))))
                              :qid @query.10))))
                          :qid @query.8))))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4)))
          :qid @query.3)))))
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

; QUERY ID: (Pulse.Lib.Core.later_credit_buy, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.later (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.implies (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.later (Term) Term)
; Equation for Pulse.Lib.Core.later
;;; Fact-ids: Name Pulse.Lib.Core.later; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(232,4-232,9); use=Pulse.Lib.Core.fst(232,4-232,9)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.later @x0) (PulseCore.InstantiatedSemantics.later @x0))
    :pattern ((Pulse.Lib.Core.later @x0))
    :qid equation_Pulse.Lib.Core.later))
  :named equation_Pulse.Lib.Core.later))
; Equation for PulseCore.InstantiatedSemantics.implies
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.implies; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(52,4-52,11); use=PulseCore.InstantiatedSemantics.fst(52,4-52,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.implies @x0 @x1)
     (PulseCore.IndirectionTheorySep.implies @x0 @x1))
    :pattern ((PulseCore.InstantiatedSemantics.implies @x0 @x1))
    :qid equation_PulseCore.InstantiatedSemantics.implies))
  :named equation_PulseCore.InstantiatedSemantics.implies))
; Equation for PulseCore.InstantiatedSemantics.later
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.later; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(54,4-54,9); use=PulseCore.InstantiatedSemantics.fst(54,4-54,9)
  (forall ((@x0 Term))
   (! (= (PulseCore.InstantiatedSemantics.later @x0) (PulseCore.IndirectionTheorySep.later @x0))
    :pattern ((PulseCore.InstantiatedSemantics.later @x0))
    :qid equation_PulseCore.InstantiatedSemantics.later))
  :named equation_PulseCore.InstantiatedSemantics.later))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.later; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(232,4-232,9); use=Pulse.Lib.Core.fst(232,4-232,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Core.later @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.later @x0))
    :qid typing_Pulse.Lib.Core.later))
  :named typing_Pulse.Lib.Core.later))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.implies; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(52,4-52,11); use=PulseCore.InstantiatedSemantics.fst(52,4-52,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.InstantiatedSemantics.implies @x0 @x1) Prims.prop))
    :pattern ((PulseCore.InstantiatedSemantics.implies @x0 @x1))
    :qid typing_PulseCore.InstantiatedSemantics.implies))
  :named typing_PulseCore.InstantiatedSemantics.implies))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.later; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(54,4-54,9); use=PulseCore.InstantiatedSemantics.fst(54,4-54,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
     (HasType (PulseCore.InstantiatedSemantics.later @x0) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.later @x0))
    :qid typing_PulseCore.InstantiatedSemantics.later))
  :named typing_PulseCore.InstantiatedSemantics.later))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Pulse.Lib.Core.slprop{Pulse.Lib.Core.timeless p}).
;   (* - Could not prove post-condition *)
;   Pulse.Lib.Core.timeless p ==> PulseCore.InstantiatedSemantics.implies (Pulse.Lib.Core.later p) p
; Context: While encoding a query
; While typechecking the top-level declaration ‘let later_elim_timeless’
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
       (HasType @x0 Tm_refine_871d4c483a400b90d0aaa19c61422280)
       ;; def=Pulse.Lib.Core.fsti(593,37-593,47); use=Pulse.Lib.Core.fst(236,53-236,54)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(593,37-593,47); use=Pulse.Lib.Core.fst(236,53-236,54)
        (Pulse.Lib.Core.timeless @x0)))
      ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(236,53-236,54)
      (or
       label_1
       ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(236,53-236,54)
       (Valid
        ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(236,53-236,54)
        (PulseCore.InstantiatedSemantics.implies (Pulse.Lib.Core.later @x0) @x0))))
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

; QUERY ID: (Pulse.Lib.Core.later_elim_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_abs_25c2722fb7d0796d73767f0e9122061a (Term Universe Term) Term)
(declare-fun Tm_abs_666fedd9e212802736d2d3871a505027 (Term Universe Term) Term)
(declare-fun Tm_refine_3b819de352ff8b715961022d6c28a739 (Universe Term Term) Term)
; haseq for Tm_refine_3b819de352ff8b715961022d6c28a739
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_exists; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(211,9-212,67); use=PulseCore.IndirectionTheorySep.fsti(211,9-212,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3b819de352ff8b715961022d6c28a739 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3b819de352ff8b715961022d6c28a739 @u0 @x1 @x2))))
    :qid haseqTm_refine_3b819de352ff8b715961022d6c28a739))
  :named haseqTm_refine_3b819de352ff8b715961022d6c28a739))
; interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a
;;; Fact-ids: Name Pulse.Lib.Core.impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(549,34-549,40); use=Pulse.Lib.Core.fst(208,4-208,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x1 @u2 @x3) @x0) (ApplyTT @x3 @x0))
    :pattern ((ApplyTT (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
  :named interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
; interpretation_Tm_abs_666fedd9e212802736d2d3871a505027
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_exists; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(211,55-211,66); use=PulseCore.IndirectionTheorySep.fsti(211,55-211,66)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_666fedd9e212802736d2d3871a505027 @x1 @u2 @x3) @x0)
     (PulseCore.IndirectionTheorySep.later (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_666fedd9e212802736d2d3871a505027 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_666fedd9e212802736d2d3871a505027))
  :named interpretation_Tm_abs_666fedd9e212802736d2d3871a505027))
; Lemma: Pulse.Lib.Core.timeless_exists
;;; Fact-ids: Name Pulse.Lib.Core.timeless_exists; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0))
      ;; def=Pulse.Lib.Core.fsti(99,14-99,38); use=Pulse.Lib.Core.fst(55,4-55,19)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fst(55,4-55,19)
         (Valid
          ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fst(55,4-55,19)
          (Pulse.Lib.Core.timeless (ApplyTT @x2 @x3))))
        :qid lemma_Pulse.Lib.Core.timeless_exists.1)))
     ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fst(55,4-55,19)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fst(55,4-55,19)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2)))
    :qid lemma_Pulse.Lib.Core.timeless_exists))
  :named lemma_Pulse.Lib.Core.timeless_exists))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_exists; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(211,9-212,67); use=PulseCore.IndirectionTheorySep.fsti(211,9-212,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3b819de352ff8b715961022d6c28a739 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fsti(211,10-211,67); use=PulseCore.IndirectionTheorySep.fsti(211,10-211,67)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(211,10-211,67); use=PulseCore.IndirectionTheorySep.fsti(211,10-211,67)
       (PulseCore.IndirectionTheorySep.implies
        (PulseCore.IndirectionTheorySep.later
         (PulseCore.IndirectionTheorySep.op_exists_Star
          @u2
          @x3
          (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x3 @u2 @x4)))
        (PulseCore.IndirectionTheorySep.op_exists_Star
         @u2
         @x3
         (Tm_abs_666fedd9e212802736d2d3871a505027 @x3 @u2 @x4))))
      ;; def=PulseCore.IndirectionTheorySep.fsti(212,9-212,66); use=PulseCore.IndirectionTheorySep.fsti(212,9-212,66)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(212,9-212,66); use=PulseCore.IndirectionTheorySep.fsti(212,9-212,66)
       (PulseCore.IndirectionTheorySep.implies
        (PulseCore.IndirectionTheorySep.op_exists_Star
         @u2
         @x3
         (Tm_abs_666fedd9e212802736d2d3871a505027 @x3 @u2 @x4))
        (PulseCore.IndirectionTheorySep.later
         (PulseCore.IndirectionTheorySep.op_exists_Star
          @u2
          @x3
          (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x3 @u2 @x4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3b819de352ff8b715961022d6c28a739 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_3b819de352ff8b715961022d6c28a739))
  :named refinement_interpretation_Tm_refine_3b819de352ff8b715961022d6c28a739))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_exists; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(211,9-212,67); use=PulseCore.IndirectionTheorySep.fsti(211,9-212,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_3b819de352ff8b715961022d6c28a739 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3b819de352ff8b715961022d6c28a739 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3b819de352ff8b715961022d6c28a739))
  :named refinement_kinding_Tm_refine_3b819de352ff8b715961022d6c28a739))
; typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a
;;; Fact-ids: Name Pulse.Lib.Core.impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(549,34-549,40); use=Pulse.Lib.Core.fst(208,4-208,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 @u1 @x2)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 @u1 @x2))
    :qid typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
  :named typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
; typing_Tm_abs_666fedd9e212802736d2d3871a505027
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_exists; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(211,55-211,66); use=PulseCore.IndirectionTheorySep.fsti(211,55-211,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 @u1 @x2)
     (Tm_arrow_ec3e994bdc546940e36859549984c665 @x0 @u1))
    :pattern ((Tm_abs_666fedd9e212802736d2d3871a505027 @x0 @u1 @x2))
    :qid typing_Tm_abs_666fedd9e212802736d2d3871a505027))
  :named typing_Tm_abs_666fedd9e212802736d2d3871a505027))
(push) ;; push{1
; universe local constant
(declare-fun uu___47 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





























(declare-fun Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c (Term Universe Term) Term)
; typing_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(241,61-241,72); use=Pulse.Lib.Core.fst(241,61-241,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x0 @u1 @x2)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x0 @u1 @x2))
    :qid typing_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c))
  :named typing_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c))
; interpretation_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fst(241,61-241,72); use=Pulse.Lib.Core.fst(241,61-241,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x1 @u2 @x3) @x0)
     (Pulse.Lib.Core.later (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c))
  :named interpretation_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c))




; Encoding query formula : forall (t: Type) (f: (_: t -> Pulse.Lib.Core.slprop)).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheorySep.implies (PulseCore.IndirectionTheorySep.later (exists*
;                   (x: t).
;                   f x))
;           (exists* (x: t). PulseCore.IndirectionTheorySep.later (f x)) /\
;         PulseCore.IndirectionTheorySep.implies (exists* (x: t).
;               PulseCore.IndirectionTheorySep.later (f x))
;           (PulseCore.IndirectionTheorySep.later (exists* (x: t). f x)))).
;     (PulseCore.IndirectionTheorySep.implies (PulseCore.IndirectionTheorySep.later (exists* (x: t).
;                 f x))
;         (exists* (x: t). PulseCore.IndirectionTheorySep.later (f x)) /\
;       PulseCore.IndirectionTheorySep.implies (exists* (x: t).
;             PulseCore.IndirectionTheorySep.later (f x))
;         (PulseCore.IndirectionTheorySep.later (exists* (x: t). f x)) ==>
;       PulseCore.IndirectionTheorySep.implies (PulseCore.IndirectionTheorySep.later (exists* (x: t).
;                 f x))
;         (exists* (x: t). PulseCore.IndirectionTheorySep.later (f x))) /\
;     (forall (any_result:
;         Prims.squash (PulseCore.IndirectionTheorySep.implies (PulseCore.IndirectionTheorySep.later (exists*
;                       (x: t).
;                       f x))
;               (exists* (x: t). PulseCore.IndirectionTheorySep.later (f x))))
;         (b:
;         Prims.squash (PulseCore.InstantiatedSemantics.implies (Pulse.Lib.Core.later (exists* (x: t).
;                       f x))
;               (exists* (x: t). Pulse.Lib.Core.later (f x)))).
;         any_result == b ==>
;         PulseCore.InstantiatedSemantics.implies (Pulse.Lib.Core.later (exists* (x: t). f x))
;           (exists* (x: t). Pulse.Lib.Core.later (f x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let later_exists’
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
       (HasType @x0 (Tm_type uu___47))
       (HasType @x1 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 uu___47)))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(239,23-242,20)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_3b819de352ff8b715961022d6c28a739 uu___47 @x0 @x1))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(239,23-242,20)
         (and
          (implies
           ;; def=PulseCore.IndirectionTheorySep.fsti(211,9-212,67); use=Pulse.Lib.Core.fst(240,84-240,96)
           (and
            ;; def=PulseCore.IndirectionTheorySep.fsti(211,10-211,67); use=Pulse.Lib.Core.fst(240,84-240,96)
            (Valid
             ;; def=PulseCore.IndirectionTheorySep.fsti(211,10-211,67); use=Pulse.Lib.Core.fst(240,84-240,96)
             (PulseCore.IndirectionTheorySep.implies
              (PulseCore.IndirectionTheorySep.later
               (PulseCore.IndirectionTheorySep.op_exists_Star
                uu___47
                @x0
                (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 uu___47 @x1)))
              (PulseCore.IndirectionTheorySep.op_exists_Star
               uu___47
               @x0
               (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 uu___47 @x1))))
            ;; def=PulseCore.IndirectionTheorySep.fsti(212,9-212,66); use=Pulse.Lib.Core.fst(240,84-240,96)
            (Valid
             ;; def=PulseCore.IndirectionTheorySep.fsti(212,9-212,66); use=Pulse.Lib.Core.fst(240,84-240,96)
             (PulseCore.IndirectionTheorySep.implies
              (PulseCore.IndirectionTheorySep.op_exists_Star
               uu___47
               @x0
               (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 uu___47 @x1))
              (PulseCore.IndirectionTheorySep.later
               (PulseCore.IndirectionTheorySep.op_exists_Star
                uu___47
                @x0
                (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 uu___47 @x1))))))
           ;; def=Pulse.Lib.Core.fst(240,21-240,76); use=Pulse.Lib.Core.fst(240,80-240,101)
           (or
            label_1
            ;; def=Pulse.Lib.Core.fst(240,21-240,76); use=Pulse.Lib.Core.fst(240,80-240,101)
            (Valid
             ;; def=Pulse.Lib.Core.fst(240,21-240,76); use=Pulse.Lib.Core.fst(240,80-240,101)
             (PulseCore.IndirectionTheorySep.implies
              (PulseCore.IndirectionTheorySep.later
               (PulseCore.IndirectionTheorySep.op_exists_Star
                uu___47
                @x0
                (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 uu___47 @x1)))
              (PulseCore.IndirectionTheorySep.op_exists_Star
               uu___47
               @x0
               (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 uu___47 @x1))))))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(239,23-242,20)
          (forall ((@x3 Term))
           (! (implies
             (HasType
              @x3
              (Prims.squash
               (PulseCore.IndirectionTheorySep.implies
                (PulseCore.IndirectionTheorySep.later
                 (PulseCore.IndirectionTheorySep.op_exists_Star
                  uu___47
                  @x0
                  (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 uu___47 @x1)))
                (PulseCore.IndirectionTheorySep.op_exists_Star
                 uu___47
                 @x0
                 (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 uu___47 @x1)))))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(239,23-242,20)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType
                  @x4
                  (Prims.squash
                   (PulseCore.InstantiatedSemantics.implies
                    (Pulse.Lib.Core.later
                     (Pulse.Lib.Core.op_exists_Star
                      uu___47
                      @x0
                      (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 uu___47 @x1)))
                    (Pulse.Lib.Core.op_exists_Star
                     uu___47
                     @x0
                     (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x0 uu___47 @x1)))))
                 ;; def=Pulse.Lib.Core.fst(240,6-241,7); use=Pulse.Lib.Core.fst(241,6-241,77)
                 (= @x3 @x4))
                ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(239,4-239,16)
                (or
                 label_2
                 ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(239,23-242,20)
                 (Valid
                  ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(239,23-242,20)
                  (PulseCore.InstantiatedSemantics.implies
                   (Pulse.Lib.Core.later
                    (Pulse.Lib.Core.op_exists_Star
                     uu___47
                     @x0
                     (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 uu___47 @x1)))
                   (Pulse.Lib.Core.op_exists_Star
                    uu___47
                    @x0
                    (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x0 uu___47 @x1))))))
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

; QUERY ID: (Pulse.Lib.Core.later_exists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c (Term Universe Term) Term)
; interpretation_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c
;;; Fact-ids: Name Pulse.Lib.Core.later_exists; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(596,116-596,127); use=Pulse.Lib.Core.fst(239,4-239,16)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x1 @u2 @x3) @x0)
     (Pulse.Lib.Core.later (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c))
  :named interpretation_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c))
; typing_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c
;;; Fact-ids: Name Pulse.Lib.Core.later_exists; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(596,116-596,127); use=Pulse.Lib.Core.fst(239,4-239,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x0 @u1 @x2)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x0 @u1 @x2))
    :qid typing_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c))
  :named typing_Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c))
(push) ;; push{1
; universe local constant
(declare-fun uu___47 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


































; Encoding query formula : forall (t: Type) (f: (_: t -> Pulse.Lib.Core.slprop)).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheorySep.implies (PulseCore.IndirectionTheorySep.later (exists*
;                   (x: t).
;                   f x))
;           (exists* (x: t). PulseCore.IndirectionTheorySep.later (f x)) /\
;         PulseCore.IndirectionTheorySep.implies (exists* (x: t).
;               PulseCore.IndirectionTheorySep.later (f x))
;           (PulseCore.IndirectionTheorySep.later (exists* (x: t). f x)))).
;     (PulseCore.IndirectionTheorySep.implies (PulseCore.IndirectionTheorySep.later (exists* (x: t).
;                 f x))
;         (exists* (x: t). PulseCore.IndirectionTheorySep.later (f x)) /\
;       PulseCore.IndirectionTheorySep.implies (exists* (x: t).
;             PulseCore.IndirectionTheorySep.later (f x))
;         (PulseCore.IndirectionTheorySep.later (exists* (x: t). f x)) ==>
;       PulseCore.IndirectionTheorySep.implies (exists* (x: t).
;             PulseCore.IndirectionTheorySep.later (f x))
;         (PulseCore.IndirectionTheorySep.later (exists* (x: t). f x))) /\
;     (forall (any_result:
;         Prims.squash (PulseCore.IndirectionTheorySep.implies (exists* (x: t).
;                   PulseCore.IndirectionTheorySep.later (f x))
;               (PulseCore.IndirectionTheorySep.later (exists* (x: t). f x))))
;         (b:
;         Prims.squash (PulseCore.InstantiatedSemantics.implies (exists* (x: t).
;                   Pulse.Lib.Core.later (f x))
;               (Pulse.Lib.Core.later (exists* (x: t). f x)))).
;         any_result == b ==>
;         PulseCore.InstantiatedSemantics.implies (exists* (x: t). Pulse.Lib.Core.later (f x))
;           (Pulse.Lib.Core.later (exists* (x: t). f x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exists_later’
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
       (HasType @x0 (Tm_type uu___47))
       (HasType @x1 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 uu___47)))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(243,23-246,20)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_3b819de352ff8b715961022d6c28a739 uu___47 @x0 @x1))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Core.fst(243,23-246,20)
         (and
          (implies
           ;; def=PulseCore.IndirectionTheorySep.fsti(211,9-212,67); use=Pulse.Lib.Core.fst(244,86-244,98)
           (and
            ;; def=PulseCore.IndirectionTheorySep.fsti(211,10-211,67); use=Pulse.Lib.Core.fst(244,86-244,98)
            (Valid
             ;; def=PulseCore.IndirectionTheorySep.fsti(211,10-211,67); use=Pulse.Lib.Core.fst(244,86-244,98)
             (PulseCore.IndirectionTheorySep.implies
              (PulseCore.IndirectionTheorySep.later
               (PulseCore.IndirectionTheorySep.op_exists_Star
                uu___47
                @x0
                (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 uu___47 @x1)))
              (PulseCore.IndirectionTheorySep.op_exists_Star
               uu___47
               @x0
               (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 uu___47 @x1))))
            ;; def=PulseCore.IndirectionTheorySep.fsti(212,9-212,66); use=Pulse.Lib.Core.fst(244,86-244,98)
            (Valid
             ;; def=PulseCore.IndirectionTheorySep.fsti(212,9-212,66); use=Pulse.Lib.Core.fst(244,86-244,98)
             (PulseCore.IndirectionTheorySep.implies
              (PulseCore.IndirectionTheorySep.op_exists_Star
               uu___47
               @x0
               (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 uu___47 @x1))
              (PulseCore.IndirectionTheorySep.later
               (PulseCore.IndirectionTheorySep.op_exists_Star
                uu___47
                @x0
                (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 uu___47 @x1))))))
           ;; def=Pulse.Lib.Core.fst(244,21-244,78); use=Pulse.Lib.Core.fst(244,82-244,103)
           (or
            label_1
            ;; def=Pulse.Lib.Core.fst(244,21-244,78); use=Pulse.Lib.Core.fst(244,82-244,103)
            (Valid
             ;; def=Pulse.Lib.Core.fst(244,21-244,78); use=Pulse.Lib.Core.fst(244,82-244,103)
             (PulseCore.IndirectionTheorySep.implies
              (PulseCore.IndirectionTheorySep.op_exists_Star
               uu___47
               @x0
               (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 uu___47 @x1))
              (PulseCore.IndirectionTheorySep.later
               (PulseCore.IndirectionTheorySep.op_exists_Star
                uu___47
                @x0
                (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 uu___47 @x1)))))))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Core.fst(243,23-246,20)
          (forall ((@x3 Term))
           (! (implies
             (HasType
              @x3
              (Prims.squash
               (PulseCore.IndirectionTheorySep.implies
                (PulseCore.IndirectionTheorySep.op_exists_Star
                 uu___47
                 @x0
                 (Tm_abs_666fedd9e212802736d2d3871a505027 @x0 uu___47 @x1))
                (PulseCore.IndirectionTheorySep.later
                 (PulseCore.IndirectionTheorySep.op_exists_Star
                  uu___47
                  @x0
                  (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 uu___47 @x1))))))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Core.fst(243,23-246,20)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType
                  @x4
                  (Prims.squash
                   (PulseCore.InstantiatedSemantics.implies
                    (Pulse.Lib.Core.op_exists_Star
                     uu___47
                     @x0
                     (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x0 uu___47 @x1))
                    (Pulse.Lib.Core.later
                     (Pulse.Lib.Core.op_exists_Star
                      uu___47
                      @x0
                      (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 uu___47 @x1))))))
                 ;; def=Pulse.Lib.Core.fst(244,6-245,7); use=Pulse.Lib.Core.fst(245,6-245,79)
                 (= @x3 @x4))
                ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(243,4-243,16)
                (or
                 label_2
                 ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(243,23-246,20)
                 (Valid
                  ;; def=PulseCore.Atomic.fsti(307,42-307,53); use=Pulse.Lib.Core.fst(243,23-246,20)
                  (PulseCore.InstantiatedSemantics.implies
                   (Pulse.Lib.Core.op_exists_Star
                    uu___47
                    @x0
                    (Tm_abs_e78d3a0048ffaa455e42e13c1de67a8c @x0 uu___47 @x1))
                   (Pulse.Lib.Core.later
                    (Pulse.Lib.Core.op_exists_Star
                     uu___47
                     @x0
                     (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 uu___47 @x1)))))))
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

; QUERY ID: (Pulse.Lib.Core.exists_later, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.equiv (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.equiv (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.equiv (Term Term) Term)
; Equation for Pulse.Lib.Core.equiv
;;; Fact-ids: Name Pulse.Lib.Core.equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(253,4-253,9); use=Pulse.Lib.Core.fst(253,4-253,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Core.equiv @x0 @x1) (PulseCore.InstantiatedSemantics.equiv @x0 @x1))
    :pattern ((Pulse.Lib.Core.equiv @x0 @x1))
    :qid equation_Pulse.Lib.Core.equiv))
  :named equation_Pulse.Lib.Core.equiv))
; Equation for PulseCore.InstantiatedSemantics.equiv
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(55,4-55,9); use=PulseCore.InstantiatedSemantics.fst(55,4-55,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.InstantiatedSemantics.equiv @x0 @x1)
     (PulseCore.IndirectionTheorySep.equiv @x0 @x1))
    :pattern ((PulseCore.InstantiatedSemantics.equiv @x0 @x1))
    :qid equation_PulseCore.InstantiatedSemantics.equiv))
  :named equation_PulseCore.InstantiatedSemantics.equiv))
; Lemma: Pulse.Lib.Core.timeless_pure
;;; Fact-ids: Name Pulse.Lib.Core.timeless_pure; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fst(43,4-43,17)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fst(43,4-43,17)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0)))
    :qid lemma_Pulse.Lib.Core.timeless_pure))
  :named lemma_Pulse.Lib.Core.timeless_pure))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fst(253,4-253,9); use=Pulse.Lib.Core.fst(253,4-253,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.equiv @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.equiv @x0 @x1))
    :qid typing_Pulse.Lib.Core.equiv))
  :named typing_Pulse.Lib.Core.equiv))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.equiv; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(215,4-215,9); use=PulseCore.IndirectionTheorySep.fsti(215,4-215,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.IndirectionTheorySep.equiv @x0 @x1) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.equiv @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.equiv))
  :named typing_PulseCore.IndirectionTheorySep.equiv))
; free var typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.equiv; Namespace PulseCore.InstantiatedSemantics
(assert
 (! ;; def=PulseCore.InstantiatedSemantics.fst(55,4-55,9); use=PulseCore.InstantiatedSemantics.fst(55,4-55,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.InstantiatedSemantics.equiv @x0 @x1) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.InstantiatedSemantics.equiv @x0 @x1))
    :qid typing_PulseCore.InstantiatedSemantics.equiv))
  :named typing_PulseCore.InstantiatedSemantics.equiv))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Pulse.Lib.Core.slprop{Pulse.Lib.Core.timeless a})
;   (b: Pulse.Lib.Core.slprop{Pulse.Lib.Core.timeless b}).
;   (* - Could not prove post-condition *)
;   PulseCore.IndirectionTheorySep.timeless a /\ PulseCore.IndirectionTheorySep.timeless b /\
;   (forall (pure_result: Prims.unit).
;       PulseCore.IndirectionTheorySep.equiv a b == PulseCore.IndirectionTheorySep.pure (a == b) ==>
;       Pulse.Lib.Core.equiv a b == Pulse.Lib.Core.pure (a == b))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equiv_elim_timeless’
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
       (HasType @x0 Tm_refine_871d4c483a400b90d0aaa19c61422280)
       (HasType @x1 Tm_refine_871d4c483a400b90d0aaa19c61422280))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Core.fst(261,55-261,69)
      (and
       ;; def=PulseCore.IndirectionTheorySep.fsti(221,51-221,61); use=Pulse.Lib.Core.fst(261,55-261,69)
       (or
        label_1
        ;; def=PulseCore.IndirectionTheorySep.fsti(221,51-221,61); use=Pulse.Lib.Core.fst(261,55-261,69)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(221,51-221,61); use=Pulse.Lib.Core.fst(261,55-261,69)
         (PulseCore.IndirectionTheorySep.timeless @x0)))
       ;; def=PulseCore.IndirectionTheorySep.fsti(221,65-221,75); use=Pulse.Lib.Core.fst(261,55-261,69)
       (or
        label_2
        ;; def=PulseCore.IndirectionTheorySep.fsti(221,65-221,75); use=Pulse.Lib.Core.fst(261,55-261,69)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(221,65-221,75); use=Pulse.Lib.Core.fst(261,55-261,69)
         (PulseCore.IndirectionTheorySep.timeless @x1)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Core.fst(261,55-261,69)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.unit)
           ;; def=PulseCore.IndirectionTheorySep.fsti(221,86-221,112); use=Pulse.Lib.Core.fst(261,55-261,69)
           (=
            (PulseCore.IndirectionTheorySep.equiv @x0 @x1)
            (PulseCore.IndirectionTheorySep.pure
             (Prims.eq2
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.slprop
              @x0
              @x1))))
          ;; def=Pulse.Lib.Core.fst(184,30-184,38); use=Pulse.Lib.Core.fst(261,50-261,74)
          (or
           label_3
           ;; def=Pulse.Lib.Core.fst(184,30-184,38); use=Pulse.Lib.Core.fst(261,50-261,74)
           (=
            (Pulse.Lib.Core.equiv @x0 @x1)
            (Pulse.Lib.Core.pure
             (Prims.eq2 (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0 @x1)))))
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

; QUERY ID: (Pulse.Lib.Core.equiv_elim_timeless, 1)
; STATUS: unsat
