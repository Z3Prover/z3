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

(declare-fun FStar.Calc.calc_pack (Universe Term Term Term Term) Term)
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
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
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun PulseCore.BaseHeapSig.disjoint_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.emp (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.join_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.pure (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.slprop (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.star (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.emp (Universe) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.slprop (Universe) Term)
(declare-fun PulseCore.Heap2.star (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.affine_prop (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.budget (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.budget@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.credits (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.current_loc (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.disjoint (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.emp (Dummy_sort) Term)
(declare-fun PulseCore.IndirectionTheorySep.full_mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.hogs_invariant (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.inames () Term)
(declare-fun PulseCore.IndirectionTheorySep.interp (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.interp@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.iref () Term)
(declare-fun PulseCore.IndirectionTheorySep.is_full (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.join (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.level (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.lift (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_invariant (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem_invariant@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.pm_slprop () Term)
(declare-fun PulseCore.IndirectionTheorySep.pure (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop () Term)
(declare-fun PulseCore.IndirectionTheorySep.star (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem_of (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics._eq () Term)
(declare-fun PulseCore.InstantiatedSemantics.emp (Dummy_sort) Term)
(declare-fun PulseCore.InstantiatedSemantics.laws (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.pure (Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop_equiv (Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.state (Dummy_sort) Term)
(declare-fun PulseCore.InstantiatedSemantics.state0 (Term) Term)
(declare-fun PulseCore.MemoryAlt.emp (Universe) Term)
(declare-fun PulseCore.MemoryAlt.equiv (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.full_mem_pred (Universe Term) Term)
(declare-fun PulseCore.MemoryAlt.mem (Universe) Term)
(declare-fun PulseCore.MemoryAlt.pure (Universe Term) Term)
(declare-fun PulseCore.MemoryAlt.slprop (Universe) Term)
(declare-fun PulseCore.MemoryAlt.star (Universe Term Term) Term)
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
; p: slprop -> q: slprop -> Prims.prop
(declare-fun Tm_arrow_1a30e5df695148d26ffd24acb81c80cc () Term)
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
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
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
(declare-fun Tm_refine_30242b3831d808e9536b86f1142ccc27 () Term)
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
; interpretation_Tm_arrow_1a30e5df695148d26ffd24acb81c80cc
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.implies; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(196,18-196,32); use=PulseCore.IndirectionTheorySep.fsti(196,18-196,32)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1a30e5df695148d26ffd24acb81c80cc)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(196,18-196,32); use=PulseCore.IndirectionTheorySep.fsti(196,18-196,32)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
          (HasType @x2 PulseCore.IndirectionTheorySep.slprop))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_1a30e5df695148d26ffd24acb81c80cc.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheorySep.fsti(196,18-196,32); use=PulseCore.IndirectionTheorySep.fsti(196,18-196,32)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.IndirectionTheorySep.slprop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_1a30e5df695148d26ffd24acb81c80cc.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_1a30e5df695148d26ffd24acb81c80cc))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_1a30e5df695148d26ffd24acb81c80cc))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_1a30e5df695148d26ffd24acb81c80cc))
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
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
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
; Equation for PulseCore.BaseHeapSig.disjoint_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.disjoint_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,4-13,16); use=PulseCore.BaseHeapSig.fsti(13,4-13,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2) (PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.disjoint_mem))
  :named equation_PulseCore.BaseHeapSig.disjoint_mem))
; Equation for PulseCore.BaseHeapSig.emp
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.emp @u0) (PulseCore.Heap2.emp @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid equation_PulseCore.BaseHeapSig.emp))
  :named equation_PulseCore.BaseHeapSig.emp))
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
; Equation for PulseCore.BaseHeapSig.slprop
;;; Fact-ids: Name PulseCore.BaseHeapSig.slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(34,4-34,10); use=PulseCore.BaseHeapSig.fsti(34,4-34,10)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.slprop @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.slprop @u0))
    :qid equation_PulseCore.BaseHeapSig.slprop))
  :named equation_PulseCore.BaseHeapSig.slprop))
; Equation for PulseCore.BaseHeapSig.star
;;; Fact-ids: Name PulseCore.BaseHeapSig.star; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(50,4-50,8); use=PulseCore.BaseHeapSig.fsti(50,4-50,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.star @u0 @x1 @x2) (PulseCore.Heap2.star @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.star @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.star))
  :named equation_PulseCore.BaseHeapSig.star))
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
; Equation for PulseCore.IndirectionTheorySep.pm_slprop
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.pm_slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (= PulseCore.IndirectionTheorySep.pm_slprop (PulseCore.MemoryAlt.slprop U_zero))
  :named equation_PulseCore.IndirectionTheorySep.pm_slprop))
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
; Equation for PulseCore.MemoryAlt.emp
;;; Fact-ids: Name PulseCore.MemoryAlt.emp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(79,4-79,7); use=PulseCore.MemoryAlt.fsti(79,4-79,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.emp @u0) (PulseCore.BaseHeapSig.emp (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.emp @u0))
    :qid equation_PulseCore.MemoryAlt.emp))
  :named equation_PulseCore.MemoryAlt.emp))
; Equation for PulseCore.MemoryAlt.mem
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.mem @u0) (PulseCore.BaseHeapSig.mem (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid equation_PulseCore.MemoryAlt.mem))
  :named equation_PulseCore.MemoryAlt.mem))
; Equation for PulseCore.MemoryAlt.pure
;;; Fact-ids: Name PulseCore.MemoryAlt.pure; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(80,4-80,8); use=PulseCore.MemoryAlt.fsti(80,4-80,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.MemoryAlt.pure @u0 @x1)
     (PulseCore.BaseHeapSig.pure (U_succ (U_succ (U_succ @u0))) @x1))
    :pattern ((PulseCore.MemoryAlt.pure @u0 @x1))
    :qid equation_PulseCore.MemoryAlt.pure))
  :named equation_PulseCore.MemoryAlt.pure))
; Equation for PulseCore.MemoryAlt.slprop
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(38,4-38,10); use=PulseCore.MemoryAlt.fsti(38,4-38,10)
  (forall ((@u0 Universe))
   (! (=
     (PulseCore.MemoryAlt.slprop @u0)
     (PulseCore.BaseHeapSig.slprop (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.slprop @u0))
    :qid equation_PulseCore.MemoryAlt.slprop))
  :named equation_PulseCore.MemoryAlt.slprop))
; Equation for PulseCore.MemoryAlt.star
;;; Fact-ids: Name PulseCore.MemoryAlt.star; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(81,4-81,8); use=PulseCore.MemoryAlt.fsti(81,4-81,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.MemoryAlt.star @u0 @x1 @x2)
     (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ @u0))) @x1 @x2))
    :pattern ((PulseCore.MemoryAlt.star @u0 @x1 @x2))
    :qid equation_PulseCore.MemoryAlt.star))
  :named equation_PulseCore.MemoryAlt.star))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.emp @u0) (PulseCore.BaseHeapSig.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.emp))
  :named function_token_typing_PulseCore.BaseHeapSig.emp))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(34,4-34,10); use=PulseCore.BaseHeapSig.fsti(34,4-34,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.slprop @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.slprop))
  :named function_token_typing_PulseCore.BaseHeapSig.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(191,4-191,7); use=PulseCore.Heap2.fsti(191,4-191,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid function_token_typing_PulseCore.Heap2.emp))
  :named function_token_typing_PulseCore.Heap2.emp))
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
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(146,4-146,10); use=PulseCore.Heap2.fsti(146,4-146,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid function_token_typing_PulseCore.Heap2.slprop))
  :named function_token_typing_PulseCore.Heap2.slprop))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.pm_slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.pm_slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.pm_slprop))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.emp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(79,4-79,7); use=PulseCore.MemoryAlt.fsti(79,4-79,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.emp @u0) (PulseCore.MemoryAlt.slprop @u0))
    :pattern ((PulseCore.MemoryAlt.emp @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.emp))
  :named function_token_typing_PulseCore.MemoryAlt.emp))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(38,4-38,10); use=PulseCore.MemoryAlt.fsti(38,4-38,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.slprop @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.slprop @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.slprop))
  :named function_token_typing_PulseCore.MemoryAlt.slprop))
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
; haseq for Tm_refine_30242b3831d808e9536b86f1142ccc27
;;; Fact-ids: Name PulseCore.Action.lift_eqs; Namespace PulseCore.Action
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_30242b3831d808e9536b86f1142ccc27))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_30242b3831d808e9536b86f1142ccc27))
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
;;; Fact-ids: Name PulseCore.Semantics.state; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Mkstate; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(55,5-55,10); use=PulseCore.Semantics.fst(55,5-55,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Semantics.state @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Semantics.state @u0))
    :qid kinding_PulseCore.Semantics.state@tok))
  :named kinding_PulseCore.Semantics.state@tok))
; kinding_Tm_arrow_1a30e5df695148d26ffd24acb81c80cc
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.implies; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_1a30e5df695148d26ffd24acb81c80cc
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_1a30e5df695148d26ffd24acb81c80cc))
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
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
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
; Lemma: PulseCore.MemoryAlt.slprop_equiv_refl
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop_equiv_refl; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.MemoryAlt.slprop @u0))
     ;; def=PulseCore.MemoryAlt.fsti(56,10-56,23); use=PulseCore.MemoryAlt.fsti(56,10-56,23)
     (Valid
      ;; def=PulseCore.MemoryAlt.fsti(56,10-56,23); use=PulseCore.MemoryAlt.fsti(56,10-56,23)
      (PulseCore.MemoryAlt.equiv @u0 @x1 @x1)))
    :pattern ((PulseCore.MemoryAlt.equiv @u0 @x1 @x1))
    :qid lemma_PulseCore.MemoryAlt.slprop_equiv_refl))
  :named lemma_PulseCore.MemoryAlt.slprop_equiv_refl))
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
;;; Fact-ids: Name PulseCore.Action.lift_eqs; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(438,9-441,74); use=PulseCore.Action.fst(438,9-441,74)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_30242b3831d808e9536b86f1142ccc27)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Action.fst(439,2-439,25); use=PulseCore.Action.fst(439,2-439,25)
      (=
       (PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.emp U_zero))
       (PulseCore.InstantiatedSemantics.emp Dummy_value))
      ;; def=PulseCore.Action.fst(440,2-440,45); use=PulseCore.Action.fst(440,2-440,45)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.prop)
         ;; def=PulseCore.Action.fst(440,13-440,44); use=PulseCore.Action.fst(440,13-440,44)
         (=
          (PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure U_zero @x2))
          (PulseCore.InstantiatedSemantics.pure @x2)))
        :qid refinement_interpretation_Tm_refine_30242b3831d808e9536b86f1142ccc27.1))
      ;; def=PulseCore.Action.fst(441,2-441,73); use=PulseCore.Action.fst(441,2-441,73)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (PulseCore.MemoryAlt.slprop U_zero))
          (HasType @x3 (PulseCore.MemoryAlt.slprop U_zero)))
         ;; def=PulseCore.Action.fst(441,15-441,72); use=PulseCore.Action.fst(441,15-441,72)
         (=
          (PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.star U_zero @x2 @x3))
          (PulseCore.IndirectionTheorySep.star
           (PulseCore.IndirectionTheorySep.lift @x2)
           (PulseCore.IndirectionTheorySep.lift @x3))))
        :qid refinement_interpretation_Tm_refine_30242b3831d808e9536b86f1142ccc27.2))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_30242b3831d808e9536b86f1142ccc27))
    :qid refinement_interpretation_Tm_refine_30242b3831d808e9536b86f1142ccc27))
  :named refinement_interpretation_Tm_refine_30242b3831d808e9536b86f1142ccc27))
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
;;; Fact-ids: Name PulseCore.Action.lift_eqs; Namespace PulseCore.Action
(assert
 (! (HasType Tm_refine_30242b3831d808e9536b86f1142ccc27 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_30242b3831d808e9536b86f1142ccc27))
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
;;; Fact-ids: Name FStar.Calc.calc_pack; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fsti(46,4-46,13); use=FStar.Calc.fsti(46,4-46,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Calc.calc_pack))
  :named typing_FStar.Calc.calc_pack))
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
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.emp @u0) (PulseCore.BaseHeapSig.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid typing_PulseCore.BaseHeapSig.emp))
  :named typing_PulseCore.BaseHeapSig.emp))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.pure; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(48,4-48,8); use=PulseCore.BaseHeapSig.fsti(48,4-48,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.prop)
     (HasType (PulseCore.BaseHeapSig.pure @u0 @x1) (PulseCore.BaseHeapSig.slprop @u0)))
    :pattern ((PulseCore.BaseHeapSig.pure @u0 @x1))
    :qid typing_PulseCore.BaseHeapSig.pure))
  :named typing_PulseCore.BaseHeapSig.pure))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(34,4-34,10); use=PulseCore.BaseHeapSig.fsti(34,4-34,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.slprop @u0))
    :qid typing_PulseCore.BaseHeapSig.slprop))
  :named typing_PulseCore.BaseHeapSig.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.star; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(50,4-50,8); use=PulseCore.BaseHeapSig.fsti(50,4-50,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.BaseHeapSig.slprop @u0))
      (HasType @x2 (PulseCore.BaseHeapSig.slprop @u0)))
     (HasType (PulseCore.BaseHeapSig.star @u0 @x1 @x2) (PulseCore.BaseHeapSig.slprop @u0)))
    :pattern ((PulseCore.BaseHeapSig.star @u0 @x1 @x2))
    :qid typing_PulseCore.BaseHeapSig.star))
  :named typing_PulseCore.BaseHeapSig.star))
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
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(191,4-191,7); use=PulseCore.Heap2.fsti(191,4-191,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid typing_PulseCore.Heap2.emp))
  :named typing_PulseCore.Heap2.emp))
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
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(146,4-146,10); use=PulseCore.Heap2.fsti(146,4-146,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid typing_PulseCore.Heap2.slprop))
  :named typing_PulseCore.Heap2.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(194,4-194,8); use=PulseCore.Heap2.fsti(194,4-194,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.slprop @u0)) (HasType @x2 (PulseCore.Heap2.slprop @u0)))
     (HasType (PulseCore.Heap2.star @u0 @x1 @x2) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.star @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.star))
  :named typing_PulseCore.Heap2.star))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.lift; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(174,4-174,8); use=PulseCore.IndirectionTheorySep.fsti(174,4-174,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.pm_slprop)
     (HasType (PulseCore.IndirectionTheorySep.lift @x0) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.lift @x0))
    :qid typing_PulseCore.IndirectionTheorySep.lift))
  :named typing_PulseCore.IndirectionTheorySep.lift))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.pm_slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.pm_slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.pm_slprop))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.emp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(79,4-79,7); use=PulseCore.MemoryAlt.fsti(79,4-79,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.emp @u0) (PulseCore.MemoryAlt.slprop @u0))
    :pattern ((PulseCore.MemoryAlt.emp @u0))
    :qid typing_PulseCore.MemoryAlt.emp))
  :named typing_PulseCore.MemoryAlt.emp))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.equiv; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(44,4-44,9); use=PulseCore.MemoryAlt.fsti(44,4-44,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.MemoryAlt.slprop @u0))
      (HasType @x2 (PulseCore.MemoryAlt.slprop @u0)))
     (HasType (PulseCore.MemoryAlt.equiv @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.MemoryAlt.equiv @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.equiv))
  :named typing_PulseCore.MemoryAlt.equiv))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.pure; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(80,4-80,8); use=PulseCore.MemoryAlt.fsti(80,4-80,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.prop)
     (HasType (PulseCore.MemoryAlt.pure @u0 @x1) (PulseCore.MemoryAlt.slprop @u0)))
    :pattern ((PulseCore.MemoryAlt.pure @u0 @x1))
    :qid typing_PulseCore.MemoryAlt.pure))
  :named typing_PulseCore.MemoryAlt.pure))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(38,4-38,10); use=PulseCore.MemoryAlt.fsti(38,4-38,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.slprop @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.slprop @u0))
    :qid typing_PulseCore.MemoryAlt.slprop))
  :named typing_PulseCore.MemoryAlt.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.star; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(81,4-81,8); use=PulseCore.MemoryAlt.fsti(81,4-81,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.MemoryAlt.slprop @u0))
      (HasType @x2 (PulseCore.MemoryAlt.slprop @u0)))
     (HasType (PulseCore.MemoryAlt.star @u0 @x1 @x2) (PulseCore.MemoryAlt.slprop @u0)))
    :pattern ((PulseCore.MemoryAlt.star @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.star))
  :named typing_PulseCore.MemoryAlt.star))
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
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_4e2d8937ab43e6646eacac16929f6ae0 () Term)
; typing_Tm_abs_4e2d8937ab43e6646eacac16929f6ae0
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_4e2d8937ab43e6646eacac16929f6ae0 Tm_arrow_1a30e5df695148d26ffd24acb81c80cc)
  :named typing_Tm_abs_4e2d8937ab43e6646eacac16929f6ae0))
; interpretation_Tm_abs_4e2d8937ab43e6646eacac16929f6ae0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fst(521,4-521,8); use=PulseCore.Action.fst(519,2-528,2)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_4e2d8937ab43e6646eacac16929f6ae0 @x0) @x1)
     (Prims.eq2
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.IndirectionTheorySep.slprop
      @x0
      @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_4e2d8937ab43e6646eacac16929f6ae0 @x0) @x1))
    :qid interpretation_Tm_abs_4e2d8937ab43e6646eacac16929f6ae0))
  :named interpretation_Tm_abs_4e2d8937ab43e6646eacac16929f6ae0))
; _: unit   -> squash (Calc.calc_pack [fun x5 y6 -> x5 == y6 <: prop]           (I.pure l_True)           (Sep.lift (Mem.pure l_True)))
(declare-fun Tm_arrow_72e392a2a57a9bbf140ab874792a7af6 () Term)
; kinding_Tm_arrow_72e392a2a57a9bbf140ab874792a7af6
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_72e392a2a57a9bbf140ab874792a7af6 (Tm_type U_zero))
  :named kinding_Tm_arrow_72e392a2a57a9bbf140ab874792a7af6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=PulseCore.Action.fst(519,2-528,2)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_72e392a2a57a9bbf140ab874792a7af6)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_72e392a2a57a9bbf140ab874792a7af6))
    :qid PulseCore.Action_pre_typing_Tm_arrow_72e392a2a57a9bbf140ab874792a7af6))
  :named PulseCore.Action_pre_typing_Tm_arrow_72e392a2a57a9bbf140ab874792a7af6))
; interpretation_Tm_arrow_72e392a2a57a9bbf140ab874792a7af6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=PulseCore.Action.fst(519,2-528,2)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_72e392a2a57a9bbf140ab874792a7af6)
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=PulseCore.Action.fst(519,2-528,2)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.unit)
         (HasType
          (ApplyTT @x0 @x1)
          (Prims.squash
           (FStar.Calc.calc_pack
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            PulseCore.IndirectionTheorySep.slprop
            (Prims.Cons
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (FStar.Preorder.relation
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.slprop)
             Tm_abs_4e2d8937ab43e6646eacac16929f6ae0
             (Prims.Nil
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              (FStar.Preorder.relation
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               PulseCore.IndirectionTheorySep.slprop)))
            (PulseCore.InstantiatedSemantics.pure Prims.l_True)
            (PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure U_zero Prims.l_True))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.Action_interpretation_Tm_arrow_72e392a2a57a9bbf140ab874792a7af6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_72e392a2a57a9bbf140ab874792a7af6))
    :qid PulseCore.Action_interpretation_Tm_arrow_72e392a2a57a9bbf140ab874792a7af6))
  :named PulseCore.Action_interpretation_Tm_arrow_72e392a2a57a9bbf140ab874792a7af6))




; _: unit   -> squash (Calc.calc_pack [(fun x7 y8 -> x7 == y8 <: prop); fun x5 y6 -> x5 == y6 <: prop]           (I.pure l_True)           (Sep.lift Mem.emp))
(declare-fun Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0 () Term)
; kinding_Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0 (Tm_type U_zero))
  :named kinding_Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=PulseCore.Action.fst(519,2-528,2)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0))
    :qid PulseCore.Action_pre_typing_Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0))
  :named PulseCore.Action_pre_typing_Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0))
; interpretation_Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=PulseCore.Action.fst(519,2-528,2)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0)
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=PulseCore.Action.fst(519,2-528,2)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.unit)
         (HasType
          (ApplyTT @x0 @x1)
          (Prims.squash
           (FStar.Calc.calc_pack
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            PulseCore.IndirectionTheorySep.slprop
            (Prims.Cons
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (FStar.Preorder.relation
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.slprop)
             Tm_abs_4e2d8937ab43e6646eacac16929f6ae0
             (Prims.Cons
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              (FStar.Preorder.relation
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               PulseCore.IndirectionTheorySep.slprop)
              Tm_abs_4e2d8937ab43e6646eacac16929f6ae0
              (Prims.Nil
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (FStar.Preorder.relation
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                PulseCore.IndirectionTheorySep.slprop))))
            (PulseCore.InstantiatedSemantics.pure Prims.l_True)
            (PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.emp U_zero))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.Action_interpretation_Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0))
    :qid PulseCore.Action_interpretation_Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0))
  :named PulseCore.Action_interpretation_Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0))







; _: unit   -> squash (Calc.calc_pack [             (fun x9 y10 -> x9 == y10 <: prop);             (fun x7 y8 -> x7 == y8 <: prop);             fun x5 y6 -> x5 == y6 <: prop           ]           (I.pure l_True)           I.emp)
(declare-fun Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79 () Term)
; kinding_Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79 (Tm_type U_zero))
  :named kinding_Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=PulseCore.Action.fst(517,2-529,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79))
    :qid PulseCore.Action_pre_typing_Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79))
  :named PulseCore.Action_pre_typing_Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79))
; interpretation_Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=PulseCore.Action.fst(517,2-529,46)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79)
     (and
      ;; def=FStar.Calc.fsti(75,6-75,36); use=PulseCore.Action.fst(517,2-529,46)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.unit)
         (HasType
          (ApplyTT @x0 @x1)
          (Prims.squash
           (FStar.Calc.calc_pack
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            PulseCore.IndirectionTheorySep.slprop
            (Prims.Cons
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (FStar.Preorder.relation
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.slprop)
             Tm_abs_4e2d8937ab43e6646eacac16929f6ae0
             (Prims.Cons
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              (FStar.Preorder.relation
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               PulseCore.IndirectionTheorySep.slprop)
              Tm_abs_4e2d8937ab43e6646eacac16929f6ae0
              (Prims.Cons
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (FStar.Preorder.relation
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                PulseCore.IndirectionTheorySep.slprop)
               Tm_abs_4e2d8937ab43e6646eacac16929f6ae0
               (Prims.Nil
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                (FStar.Preorder.relation
                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                 PulseCore.IndirectionTheorySep.slprop)))))
            (PulseCore.InstantiatedSemantics.pure Prims.l_True)
            (PulseCore.InstantiatedSemantics.emp Dummy_value)))))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.Action_interpretation_Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79))
    :qid PulseCore.Action_interpretation_Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79))
  :named PulseCore.Action_interpretation_Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79))
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     PulseCore.MemoryAlt.equiv (PulseCore.MemoryAlt.pure Prims.l_True) PulseCore.MemoryAlt.emp ==>
;     (forall (pure_result: Prims.unit).
;         (PulseCore.InstantiatedSemantics.slprop_equiv (PulseCore.InstantiatedSemantics.pure Prims.l_True
;               )
;             PulseCore.InstantiatedSemantics.emp <==>
;           PulseCore.InstantiatedSemantics.pure Prims.l_True == PulseCore.InstantiatedSemantics.emp) ==>
;         (forall (_: Prims.unit).
;             (* - Could not prove post-condition *)
;             (forall (_: Prims.unit).
;                 (* - Could not prove post-condition *)
;                 (forall (_: Prims.unit).
;                     (* - Could not prove post-condition *)
;                     forall (_: Prims.unit).
;                       (* - Could not prove post-condition *)
;                       forall (b:
;                         Prims.squash (PulseCore.IndirectionTheorySep.lift PulseCore.MemoryAlt.emp ==
;                             PulseCore.InstantiatedSemantics.emp /\
;                             (forall (p: Prims.prop).
;                                 PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure p) ==
;                                 PulseCore.InstantiatedSemantics.pure p) /\
;                             (forall (p: PulseCore.MemoryAlt.slprop) (q: PulseCore.MemoryAlt.slprop).
;                                 PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.star p q) ==
;                                 PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.lift
;                                       p)
;                                   (PulseCore.IndirectionTheorySep.lift q)))).
;                         PulseCore.IndirectionTheorySep.lift PulseCore.MemoryAlt.emp ==
;                         PulseCore.InstantiatedSemantics.emp /\
;                         (forall (p: Prims.prop).
;                             PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure p) ==
;                             PulseCore.InstantiatedSemantics.pure p) /\
;                         (forall (p: PulseCore.MemoryAlt.slprop) (q: PulseCore.MemoryAlt.slprop).
;                             PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.star p q) ==
;                             PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.lift
;                                   p)
;                               (PulseCore.IndirectionTheorySep.lift q)) ==>
;                         PulseCore.InstantiatedSemantics.pure Prims.l_True ==
;                         PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure Prims.l_True)) /\
;                 (forall (any_result:
;                     (_: Prims.unit
;                         -> Prims.squash (FStar.Calc.calc_pack [fun x5 y6 -> x5 == y6 <: Prims.prop]
;                                 (PulseCore.InstantiatedSemantics.pure Prims.l_True)
;                                 (PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure Prims.l_True
;                                       )))))
;                     (_: Prims.unit).
;                     (* - Could not prove post-condition *)
;                     forall (pure_result: Prims.unit).
;                       PulseCore.MemoryAlt.equiv (PulseCore.MemoryAlt.pure Prims.l_True)
;                         PulseCore.MemoryAlt.emp ==>
;                       PulseCore.MemoryAlt.equiv (PulseCore.MemoryAlt.pure Prims.l_True)
;                         PulseCore.MemoryAlt.emp /\
;                       (forall (pure_result: Prims.unit).
;                           PulseCore.MemoryAlt.pure Prims.l_True == PulseCore.MemoryAlt.emp ==>
;                           PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure Prims.l_True
;                             ) ==
;                           PulseCore.IndirectionTheorySep.lift PulseCore.MemoryAlt.emp))) /\
;             (forall (any_result:
;                 (_: Prims.unit
;                     -> Prims.squash (FStar.Calc.calc_pack [
;                               (fun x7 y8 -> x7 == y8 <: Prims.prop);
;                               fun x5 y6 -> x5 == y6 <: Prims.prop
;                             ]
;                             (PulseCore.InstantiatedSemantics.pure Prims.l_True)
;                             (PulseCore.IndirectionTheorySep.lift PulseCore.MemoryAlt.emp))))
;                 (_: Prims.unit).
;                 (* - Could not prove post-condition *)
;                 forall (b:
;                   Prims.squash (PulseCore.IndirectionTheorySep.lift PulseCore.MemoryAlt.emp ==
;                       PulseCore.InstantiatedSemantics.emp /\
;                       (forall (p: Prims.prop).
;                           PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure p) ==
;                           PulseCore.InstantiatedSemantics.pure p) /\
;                       (forall (p: PulseCore.MemoryAlt.slprop) (q: PulseCore.MemoryAlt.slprop).
;                           PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.star p q) ==
;                           PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.lift p
;                             )
;                             (PulseCore.IndirectionTheorySep.lift q)))).
;                   PulseCore.IndirectionTheorySep.lift PulseCore.MemoryAlt.emp ==
;                   PulseCore.InstantiatedSemantics.emp /\
;                   (forall (p: Prims.prop).
;                       PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.pure p) ==
;                       PulseCore.InstantiatedSemantics.pure p) /\
;                   (forall (p: PulseCore.MemoryAlt.slprop) (q: PulseCore.MemoryAlt.slprop).
;                       PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.star p q) ==
;                       PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.lift p)
;                         (PulseCore.IndirectionTheorySep.lift q)) ==>
;                   PulseCore.IndirectionTheorySep.lift PulseCore.MemoryAlt.emp ==
;                   PulseCore.InstantiatedSemantics.emp)) /\
;         (forall (any_result:
;             (_: Prims.unit
;                 -> Prims.squash (FStar.Calc.calc_pack [
;                           (fun x9 y10 -> x9 == y10 <: Prims.prop);
;                           (fun x7 y8 -> x7 == y8 <: Prims.prop);
;                           fun x5 y6 -> x5 == y6 <: Prims.prop
;                         ]
;                         (PulseCore.InstantiatedSemantics.pure Prims.l_True)
;                         PulseCore.InstantiatedSemantics.emp))).
;             FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;               "Could not prove that this calc-chain is compatible"
;               (forall (x: PulseCore.IndirectionTheorySep.slprop)
;                   (y: PulseCore.IndirectionTheorySep.slprop).
;                   (exists (w: PulseCore.IndirectionTheorySep.slprop).
;                       (exists (w: PulseCore.IndirectionTheorySep.slprop).
;                           (exists (w: PulseCore.IndirectionTheorySep.slprop). x == w /\ w == w) /\
;                           w == w) /\ w == y) ==>
;                   x == y) /\
;             (forall (pure_result: Prims.unit).
;                 PulseCore.InstantiatedSemantics.pure Prims.l_True ==
;                 PulseCore.InstantiatedSemantics.emp ==>
;                 Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (PulseCore.InstantiatedSemantics.pure
;                           Prims.l_True)
;                       (PulseCore.InstantiatedSemantics.pure Prims.l_True)) ==
;                 Prims.squash (PulseCore.InstantiatedSemantics.slprop_equiv (PulseCore.InstantiatedSemantics.pure
;                           Prims.l_True)
;                       PulseCore.InstantiatedSemantics.emp))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pure_true’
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
      ;; def=Prims.fst(409,36-409,97); use=PulseCore.Action.fst(517,6-517,19)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.unit)
          ;; def=PulseCore.MemoryAlt.fsti(96,10-96,33); use=PulseCore.Action.fst(517,6-517,19)
          (Valid
           ;; def=PulseCore.MemoryAlt.fsti(96,10-96,33); use=PulseCore.Action.fst(517,6-517,19)
           (PulseCore.MemoryAlt.equiv
            U_zero
            (PulseCore.MemoryAlt.pure U_zero Prims.l_True)
            (PulseCore.MemoryAlt.emp U_zero))))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.Action.fst(518,2-518,19)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=PulseCore.InstantiatedSemantics.fsti(57,8-57,38); use=PulseCore.Action.fst(518,2-518,19)
             (iff
              ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=PulseCore.Action.fst(518,2-518,19)
              (Valid
               ;; def=PulseCore.InstantiatedSemantics.fsti(57,9-57,27); use=PulseCore.Action.fst(518,2-518,19)
               (PulseCore.InstantiatedSemantics.slprop_equiv
                (PulseCore.InstantiatedSemantics.pure Prims.l_True)
                (PulseCore.InstantiatedSemantics.emp Dummy_value)))
              ;; def=PulseCore.InstantiatedSemantics.fsti(57,33-57,37); use=PulseCore.Action.fst(518,2-518,19)
              (=
               (PulseCore.InstantiatedSemantics.pure Prims.l_True)
               (PulseCore.InstantiatedSemantics.emp Dummy_value))))
            ;; def=Prims.fst(427,77-427,89); use=PulseCore.Action.fst(517,2-529,46)
            (and
             ;; def=PulseCore.Action.fst(517,2-529,46); use=PulseCore.Action.fst(517,2-529,46)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Prims.unit)
                ;; def=Prims.fst(427,77-427,89); use=PulseCore.Action.fst(519,2-528,2)
                (and
                 ;; def=PulseCore.Action.fst(519,2-528,2); use=PulseCore.Action.fst(519,2-528,2)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 Prims.unit)
                    ;; def=Prims.fst(427,77-427,89); use=PulseCore.Action.fst(519,2-528,2)
                    (and
                     ;; def=PulseCore.Action.fst(519,2-528,2); use=PulseCore.Action.fst(519,2-528,2)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 Prims.unit)
                        ;; def=PulseCore.Action.fst(519,2-528,2); use=PulseCore.Action.fst(519,2-528,2)
                        (forall ((@x6 Term))
                         (! (implies
                           (HasType @x6 Prims.unit)
                           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Action.fst(521,11-521,22)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 Tm_refine_30242b3831d808e9536b86f1142ccc27)
                               ;; def=PulseCore.Action.fst(439,2-439,25); use=PulseCore.Action.fst(521,11-521,19)
                               (=
                                (PulseCore.IndirectionTheorySep.lift
                                 (PulseCore.MemoryAlt.emp U_zero))
                                (PulseCore.InstantiatedSemantics.emp Dummy_value))
                               ;; def=PulseCore.Action.fst(440,2-440,45); use=PulseCore.Action.fst(521,11-521,19)
                               (forall ((@x8 Term))
                                (! (implies
                                  (HasType @x8 Prims.prop)
                                  ;; def=PulseCore.Action.fst(440,13-440,44); use=PulseCore.Action.fst(521,11-521,19)
                                  (=
                                   (PulseCore.IndirectionTheorySep.lift
                                    (PulseCore.MemoryAlt.pure U_zero @x8))
                                   (PulseCore.InstantiatedSemantics.pure @x8)))
                                 :qid @query.8))
                               ;; def=PulseCore.Action.fst(441,2-441,73); use=PulseCore.Action.fst(521,11-521,19)
                               (forall ((@x8 Term) (@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 (PulseCore.MemoryAlt.slprop U_zero))
                                   (HasType @x9 (PulseCore.MemoryAlt.slprop U_zero)))
                                  ;; def=PulseCore.Action.fst(441,15-441,72); use=PulseCore.Action.fst(521,11-521,19)
                                  (=
                                   (PulseCore.IndirectionTheorySep.lift
                                    (PulseCore.MemoryAlt.star U_zero @x8 @x9))
                                   (PulseCore.IndirectionTheorySep.star
                                    (PulseCore.IndirectionTheorySep.lift @x8)
                                    (PulseCore.IndirectionTheorySep.lift @x9))))
                                 :qid @query.9)))
                              ;; def=PulseCore.Action.fst(521,4-521,8); use=PulseCore.Action.fst(521,11-521,22)
                              (or
                               label_1
                               ;; def=PulseCore.Action.fst(521,4-521,8); use=PulseCore.Action.fst(521,11-521,22)
                               (=
                                (PulseCore.InstantiatedSemantics.pure Prims.l_True)
                                (PulseCore.IndirectionTheorySep.lift
                                 (PulseCore.MemoryAlt.pure U_zero Prims.l_True)))))
                             :qid @query.7)))
                          :qid @query.6)))
                       :qid @query.5))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.Action.fst(519,2-528,2)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 Tm_arrow_72e392a2a57a9bbf140ab874792a7af6)
                        ;; def=PulseCore.Action.fst(519,2-528,2); use=PulseCore.Action.fst(519,2-528,2)
                        (forall ((@x6 Term))
                         (! (implies
                           (HasType @x6 Prims.unit)
                           ;; def=Prims.fst(409,36-409,97); use=PulseCore.Action.fst(523,16-523,29)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 Prims.unit)
                               ;; def=PulseCore.MemoryAlt.fsti(96,10-96,33); use=PulseCore.Action.fst(523,16-523,29)
                               (Valid
                                ;; def=PulseCore.MemoryAlt.fsti(96,10-96,33); use=PulseCore.Action.fst(523,16-523,29)
                                (PulseCore.MemoryAlt.equiv
                                 U_zero
                                 (PulseCore.MemoryAlt.pure U_zero Prims.l_True)
                                 (PulseCore.MemoryAlt.emp U_zero))))
                              ;; def=Prims.fst(409,29-409,97); use=PulseCore.Action.fst(524,16-524,37)
                              (and
                               ;; def=PulseCore.MemoryAlt.fsti(52,14-52,25); use=PulseCore.Action.fst(524,16-524,37)
                               (or
                                label_2
                                ;; def=PulseCore.MemoryAlt.fsti(52,14-52,25); use=PulseCore.Action.fst(524,16-524,37)
                                (Valid
                                 ;; def=PulseCore.MemoryAlt.fsti(52,14-52,25); use=PulseCore.Action.fst(524,16-524,37)
                                 (PulseCore.MemoryAlt.equiv
                                  U_zero
                                  (PulseCore.MemoryAlt.pure U_zero Prims.l_True)
                                  (PulseCore.MemoryAlt.emp U_zero))))
                               ;; def=Prims.fst(409,36-409,97); use=PulseCore.Action.fst(524,16-524,37)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 Prims.unit)
                                   ;; def=PulseCore.MemoryAlt.fsti(53,13-53,19); use=PulseCore.Action.fst(524,16-524,37)
                                   (=
                                    (PulseCore.MemoryAlt.pure U_zero Prims.l_True)
                                    (PulseCore.MemoryAlt.emp U_zero)))
                                  ;; def=PulseCore.Action.fst(523,4-523,8); use=PulseCore.Action.fst(524,12-524,61)
                                  (or
                                   label_3
                                   ;; def=PulseCore.Action.fst(523,4-523,8); use=PulseCore.Action.fst(524,12-524,61)
                                   (=
                                    (PulseCore.IndirectionTheorySep.lift
                                     (PulseCore.MemoryAlt.pure U_zero Prims.l_True))
                                    (PulseCore.IndirectionTheorySep.lift
                                     (PulseCore.MemoryAlt.emp U_zero)))))
                                 :qid @query.13))))
                             :qid @query.12)))
                          :qid @query.11)))
                       :qid @query.10))))
                   :qid @query.4))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Action.fst(519,2-528,2)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 Tm_arrow_b0f8635b5197604c557ebcc3edc4b5a0)
                    ;; def=PulseCore.Action.fst(519,2-528,2); use=PulseCore.Action.fst(519,2-528,2)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 Prims.unit)
                       ;; def=Prims.fst(381,28-381,49); use=PulseCore.Action.fst(526,11-526,22)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 Tm_refine_30242b3831d808e9536b86f1142ccc27)
                           ;; def=PulseCore.Action.fst(439,2-439,25); use=PulseCore.Action.fst(526,11-526,19)
                           (=
                            (PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.emp U_zero))
                            (PulseCore.InstantiatedSemantics.emp Dummy_value))
                           ;; def=PulseCore.Action.fst(440,2-440,45); use=PulseCore.Action.fst(526,11-526,19)
                           (forall ((@x7 Term))
                            (! (implies
                              (HasType @x7 Prims.prop)
                              ;; def=PulseCore.Action.fst(440,13-440,44); use=PulseCore.Action.fst(526,11-526,19)
                              (=
                               (PulseCore.IndirectionTheorySep.lift
                                (PulseCore.MemoryAlt.pure U_zero @x7))
                               (PulseCore.InstantiatedSemantics.pure @x7)))
                             :qid @query.17))
                           ;; def=PulseCore.Action.fst(441,2-441,73); use=PulseCore.Action.fst(526,11-526,19)
                           (forall ((@x7 Term) (@x8 Term))
                            (! (implies
                              (and
                               (HasType @x7 (PulseCore.MemoryAlt.slprop U_zero))
                               (HasType @x8 (PulseCore.MemoryAlt.slprop U_zero)))
                              ;; def=PulseCore.Action.fst(441,15-441,72); use=PulseCore.Action.fst(526,11-526,19)
                              (=
                               (PulseCore.IndirectionTheorySep.lift
                                (PulseCore.MemoryAlt.star U_zero @x7 @x8))
                               (PulseCore.IndirectionTheorySep.star
                                (PulseCore.IndirectionTheorySep.lift @x7)
                                (PulseCore.IndirectionTheorySep.lift @x8))))
                             :qid @query.18)))
                          ;; def=PulseCore.Action.fst(526,4-526,8); use=PulseCore.Action.fst(526,11-526,22)
                          (or
                           label_4
                           ;; def=PulseCore.Action.fst(526,4-526,8); use=PulseCore.Action.fst(526,11-526,22)
                           (=
                            (PulseCore.IndirectionTheorySep.lift (PulseCore.MemoryAlt.emp U_zero))
                            (PulseCore.InstantiatedSemantics.emp Dummy_value))))
                         :qid @query.16)))
                      :qid @query.15)))
                   :qid @query.14))))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Action.fst(517,2-529,46)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 Tm_arrow_f129c9abc14ee5fe0a4d1e1a1bb37c79)
                ;; def=Prims.fst(409,29-409,97); use=PulseCore.Action.fst(517,2-529,46)
                (and
                 ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
                 (forall ((@x4 Term) (@x5 Term))
                  (! (implies
                    (and
                     (HasType @x4 PulseCore.IndirectionTheorySep.slprop)
                     (HasType @x5 PulseCore.IndirectionTheorySep.slprop)
                     ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                     (exists ((@x6 Term))
                      (! (and
                        (HasType @x6 PulseCore.IndirectionTheorySep.slprop)
                        ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                        (exists ((@x7 Term))
                         (! (and
                           (HasType @x7 PulseCore.IndirectionTheorySep.slprop)
                           ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                           (exists ((@x8 Term))
                            (! (and
                              (HasType @x8 PulseCore.IndirectionTheorySep.slprop)
                              ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                              (= @x4 @x8)
                              ;; def=PulseCore.Action.fst(521,4-521,8); use=PulseCore.Action.fst(517,2-529,46)
                              (= @x8 @x7))
                             :qid @query.23))
                           ;; def=PulseCore.Action.fst(523,4-523,8); use=PulseCore.Action.fst(517,2-529,46)
                           (= @x7 @x6))
                          :qid @query.22))
                        ;; def=PulseCore.Action.fst(526,4-526,8); use=PulseCore.Action.fst(517,2-529,46)
                        (= @x6 @x5))
                       :qid @query.21)))
                    ;; def=PulseCore.Action.fst(519,7-519,11); use=PulseCore.Action.fst(517,2-529,46)
                    (or
                     label_5
                     ;; def=PulseCore.Action.fst(519,7-519,11); use=PulseCore.Action.fst(517,2-529,46)
                     (= @x4 @x5)))
                   :qid @query.20))
                 ;; def=Prims.fst(409,36-409,97); use=PulseCore.Action.fst(517,2-529,46)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=PulseCore.Action.fst(519,7-519,11); use=PulseCore.Action.fst(517,2-529,46)
                     (=
                      (PulseCore.InstantiatedSemantics.pure Prims.l_True)
                      (PulseCore.InstantiatedSemantics.emp Dummy_value)))
                    ;; def=FStar.Pervasives.fsti(645,44-645,52); use=PulseCore.Action.fst(529,11-529,13)
                    (or
                     label_6
                     ;; def=FStar.Pervasives.fsti(645,44-645,52); use=PulseCore.Action.fst(529,11-529,13)
                     (=
                      (Prims.squash
                       (PulseCore.InstantiatedSemantics.slprop_equiv
                        (PulseCore.InstantiatedSemantics.pure Prims.l_True)
                        (PulseCore.InstantiatedSemantics.pure Prims.l_True)))
                      (Prims.squash
                       (PulseCore.InstantiatedSemantics.slprop_equiv
                        (PulseCore.InstantiatedSemantics.pure Prims.l_True)
                        (PulseCore.InstantiatedSemantics.emp Dummy_value))))))
                   :qid @query.24))))
               :qid @query.19))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Action.pure_true, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.GhostSet.disjoint (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.equal (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.intersect (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
; Constructor
(declare-fun PulseCore.Action.Atomic () Term)
; data constructor proxy: PulseCore.Action.Atomic
(declare-fun PulseCore.Action.Atomic@tok () Term)
; Constructor
(declare-fun PulseCore.Action.Ghost () Term)
; data constructor proxy: PulseCore.Action.Ghost
(declare-fun PulseCore.Action.Ghost@tok () Term)
(declare-fun PulseCore.Action.as_action_kind (Term) Term)
(declare-fun PulseCore.Action.emp_inames (Dummy_sort) Term)
(declare-fun PulseCore.Action.inames () Term)
(declare-fun PulseCore.Action.map_post (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.Action.map_post@tok (Universe Universe) Term)
(declare-fun PulseCore.Action.op_Slash_Bang (Term Term) Term)
; Constructor
(declare-fun PulseCore.Action.reifiability () Term)
(declare-fun PulseCore.Action.thunk (Term Term) Term)
(declare-fun PulseCore.Action.thunk@tok () Term)
; Constructor
(declare-fun PulseCore.IndirectionTheoryActions.ATOMIC () Term)
; data constructor proxy: PulseCore.IndirectionTheoryActions.ATOMIC
(declare-fun PulseCore.IndirectionTheoryActions.ATOMIC@tok () Term)
; Constructor
(declare-fun PulseCore.IndirectionTheoryActions.GHOST () Term)
; data constructor proxy: PulseCore.IndirectionTheoryActions.GHOST
(declare-fun PulseCore.IndirectionTheoryActions.GHOST@tok () Term)
; Constructor
(declare-fun PulseCore.IndirectionTheoryActions.action_kind () Term)
(declare-fun PulseCore.IndirectionTheoryActions.uu___is_ATOMIC (Term) Term)
(declare-fun PulseCore.IndirectionTheoryActions.uu___is_GHOST (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.hogs_inames_ok (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.inames_ok (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.is_ghost_action (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.op_exists_Star (Universe Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.op_exists_Star (Universe Term Term) Term)
(declare-fun PulseCore.InstantiatedSemantics.slprop () Term)
(declare-fun Tm_abs_7358bb1256b6e64970c6650590cbe31b (Term Universe Term) Term)
(declare-fun Tm_abs_9ab6484c26233278ae2ce2624140b792 (Term Universe Term Term) Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; p: I.slprop -> _: unit -> I.slprop
(declare-fun Tm_arrow_ae92f7088a09737ca7187ca835f45069 () Term)
; _: a -> I.slprop
(declare-fun Tm_arrow_b99b31520a19c12ff644a19b23356e25 (Term Universe) Term)
; f: (_: b -> a) -> post: (_: a -> I.slprop) -> _: b -> I.slprop
(declare-fun Tm_arrow_f968098ec4b7660a41dbdb08425d033d (Universe Universe) Term)
(declare-fun Tm_refine_423b104108dddfa6b2405188c6465aff (Universe Term Term) Term)
(declare-fun Tm_refine_fccee4bf0df29891123b0c1539038bc9 () Term)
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
(define-fun is-PulseCore.Action.Atomic ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 PulseCore.Action.Atomic)))
; Discriminator definition
(define-fun is-PulseCore.Action.Ghost ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 128) (= __@x0 PulseCore.Action.Ghost)))
; Discriminator definition
(define-fun is-PulseCore.IndirectionTheoryActions.ATOMIC ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 PulseCore.IndirectionTheoryActions.ATOMIC)))
; Discriminator definition
(define-fun is-PulseCore.IndirectionTheoryActions.GHOST ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 PulseCore.IndirectionTheoryActions.GHOST)))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Action.bind_ghost; Namespace PulseCore.Action
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Action.map_post@tok @u0 @u1) @x2) @x3) @x4) @x5))
    :pattern ((PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_374506eb9fe357a1db11d15273eca4d2))
  :named @kick_partial_app_374506eb9fe357a1db11d15273eca4d2))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Action.bind_atomic; Namespace PulseCore.Action
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Action.map_post@tok @u0 @u1) @x2) @x3) @x4) @x5))
    :pattern ((PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_8391bad98b7aa814381cbd286c8a12fa))
  :named @kick_partial_app_8391bad98b7aa814381cbd286c8a12fa))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Action.intro_exists'; Namespace PulseCore.Action
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.Action.thunk@tok))
  :named @kick_partial_app_892f1d968d3b04047c8a4005e4985ca1))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.FunctionalExtensionality.on; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; interpretation_Tm_arrow_ae92f7088a09737ca7187ca835f45069
;;; Fact-ids: Name PulseCore.Action.thunk; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(544,13-544,34); use=PulseCore.Action.fst(544,13-544,40)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ae92f7088a09737ca7187ca835f45069)
     (and
      ;; def=PulseCore.Action.fst(544,13-544,34); use=PulseCore.Action.fst(544,13-544,40)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 PulseCore.InstantiatedSemantics.slprop) (HasType @x2 Prims.unit))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) PulseCore.InstantiatedSemantics.slprop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid PulseCore.Action_interpretation_Tm_arrow_ae92f7088a09737ca7187ca835f45069.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Action.fst(544,13-544,34); use=PulseCore.Action.fst(544,13-544,40)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.InstantiatedSemantics.slprop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.Action_interpretation_Tm_arrow_ae92f7088a09737ca7187ca835f45069.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_ae92f7088a09737ca7187ca835f45069))
    :qid PulseCore.Action_interpretation_Tm_arrow_ae92f7088a09737ca7187ca835f45069))
  :named PulseCore.Action_interpretation_Tm_arrow_ae92f7088a09737ca7187ca835f45069))
; interpretation_Tm_arrow_b99b31520a19c12ff644a19b23356e25
;;; Fact-ids: Name PulseCore.Action.pre_act; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(121,5-125,21); use=PulseCore.Action.fst(125,10-125,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u2))
     (and
      ;; def=PulseCore.Action.fst(121,5-125,21); use=PulseCore.Action.fst(125,10-125,21)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) PulseCore.InstantiatedSemantics.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Action_interpretation_Tm_arrow_b99b31520a19c12ff644a19b23356e25.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x1 @u2)))
    :qid PulseCore.Action_interpretation_Tm_arrow_b99b31520a19c12ff644a19b23356e25))
  :named PulseCore.Action_interpretation_Tm_arrow_b99b31520a19c12ff644a19b23356e25))
; interpretation_Tm_arrow_f968098ec4b7660a41dbdb08425d033d
;;; Fact-ids: Name PulseCore.Action.map_post; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(128,14-128,45); use=PulseCore.Action.fst(128,23-128,45)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f968098ec4b7660a41dbdb08425d033d @u1 @u2))
     (and
      ;; def=PulseCore.Action.fst(128,14-128,45); use=PulseCore.Action.fst(128,23-128,45)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x3 @u2 @u1))
          (HasType @x6 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x3 @u1)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x4 @u2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid PulseCore.Action_interpretation_Tm_arrow_f968098ec4b7660a41dbdb08425d033d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Action.fst(128,14-128,45); use=PulseCore.Action.fst(128,23-128,45)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Action_interpretation_Tm_arrow_f968098ec4b7660a41dbdb08425d033d.2))
      ;; def=PulseCore.Action.fst(128,14-128,45); use=PulseCore.Action.fst(128,23-128,45)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid PulseCore.Action_interpretation_Tm_arrow_f968098ec4b7660a41dbdb08425d033d.3))
      ;; def=PulseCore.Action.fst(128,14-128,45); use=PulseCore.Action.fst(128,23-128,45)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x3 @u2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid PulseCore.Action_interpretation_Tm_arrow_f968098ec4b7660a41dbdb08425d033d.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f968098ec4b7660a41dbdb08425d033d @u1 @u2)))
    :qid PulseCore.Action_interpretation_Tm_arrow_f968098ec4b7660a41dbdb08425d033d))
  :named PulseCore.Action_interpretation_Tm_arrow_f968098ec4b7660a41dbdb08425d033d))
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
; Assumption: PulseCore.Action.reifiability__uu___haseq
;;; Fact-ids: Name PulseCore.Action.reifiability__uu___haseq; Namespace PulseCore.Action
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.Action.reifiability))
  :named assumption_PulseCore.Action.reifiability__uu___haseq))
; Assumption: PulseCore.IndirectionTheoryActions.action_kind__uu___haseq
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind__uu___haseq; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.IndirectionTheoryActions.action_kind))
  :named assumption_PulseCore.IndirectionTheoryActions.action_kind__uu___haseq))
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
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= 130 (Term_constr_id PulseCore.Action.Atomic))
  :named constructor_distinct_PulseCore.Action.Atomic))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= 128 (Term_constr_id PulseCore.Action.Ghost))
  :named constructor_distinct_PulseCore.Action.Ghost))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= 122 (Term_constr_id PulseCore.Action.reifiability))
  :named constructor_distinct_PulseCore.Action.reifiability))
; Constructor distinct
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (= 109 (Term_constr_id PulseCore.IndirectionTheoryActions.ATOMIC))
  :named constructor_distinct_PulseCore.IndirectionTheoryActions.ATOMIC))
; Constructor distinct
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (= 107 (Term_constr_id PulseCore.IndirectionTheoryActions.GHOST))
  :named constructor_distinct_PulseCore.IndirectionTheoryActions.GHOST))
; Constructor distinct
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (= 101 (Term_constr_id PulseCore.IndirectionTheoryActions.action_kind))
  :named constructor_distinct_PulseCore.IndirectionTheoryActions.action_kind))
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
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(29,3-29,9); use=PulseCore.Action.fsti(29,3-29,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Action.Atomic PulseCore.Action.reifiability)
    :pattern ((HasTypeFuel @u0 PulseCore.Action.Atomic PulseCore.Action.reifiability))
    :qid data_typing_intro_PulseCore.Action.Atomic@tok))
  :named data_typing_intro_PulseCore.Action.Atomic@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(28,3-28,8); use=PulseCore.Action.fsti(28,3-28,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Action.Ghost PulseCore.Action.reifiability)
    :pattern ((HasTypeFuel @u0 PulseCore.Action.Ghost PulseCore.Action.reifiability))
    :qid data_typing_intro_PulseCore.Action.Ghost@tok))
  :named data_typing_intro_PulseCore.Action.Ghost@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fsti(9,2-9,8); use=PulseCore.IndirectionTheoryActions.fsti(9,2-9,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     PulseCore.IndirectionTheoryActions.ATOMIC
     PulseCore.IndirectionTheoryActions.action_kind)
    :pattern
     ((HasTypeFuel
       @u0
       PulseCore.IndirectionTheoryActions.ATOMIC
       PulseCore.IndirectionTheoryActions.action_kind))
    :qid data_typing_intro_PulseCore.IndirectionTheoryActions.ATOMIC@tok))
  :named data_typing_intro_PulseCore.IndirectionTheoryActions.ATOMIC@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fsti(8,2-8,7); use=PulseCore.IndirectionTheoryActions.fsti(8,2-8,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     PulseCore.IndirectionTheoryActions.GHOST
     PulseCore.IndirectionTheoryActions.action_kind)
    :pattern
     ((HasTypeFuel
       @u0
       PulseCore.IndirectionTheoryActions.GHOST
       PulseCore.IndirectionTheoryActions.action_kind))
    :qid data_typing_intro_PulseCore.IndirectionTheoryActions.GHOST@tok))
  :named data_typing_intro_PulseCore.IndirectionTheoryActions.GHOST@tok))
; Discriminator equation
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.uu___is_ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fsti(9,2-9,8); use=PulseCore.IndirectionTheoryActions.fsti(9,2-9,8)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheoryActions.uu___is_ATOMIC @x0)
     (BoxBool (is-PulseCore.IndirectionTheoryActions.ATOMIC @x0)))
    :pattern ((PulseCore.IndirectionTheoryActions.uu___is_ATOMIC @x0))
    :qid disc_equation_PulseCore.IndirectionTheoryActions.ATOMIC))
  :named disc_equation_PulseCore.IndirectionTheoryActions.ATOMIC))
; Discriminator equation
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.uu___is_GHOST; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fsti(8,2-8,7); use=PulseCore.IndirectionTheoryActions.fsti(8,2-8,7)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheoryActions.uu___is_GHOST @x0)
     (BoxBool (is-PulseCore.IndirectionTheoryActions.GHOST @x0)))
    :pattern ((PulseCore.IndirectionTheoryActions.uu___is_GHOST @x0))
    :qid disc_equation_PulseCore.IndirectionTheoryActions.GHOST))
  :named disc_equation_PulseCore.IndirectionTheoryActions.GHOST))
; equality for proxy
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.Atomic@tok PulseCore.Action.Atomic)
  :named equality_tok_PulseCore.Action.Atomic@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.Ghost@tok PulseCore.Action.Ghost)
  :named equality_tok_PulseCore.Action.Ghost@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (= PulseCore.IndirectionTheoryActions.ATOMIC@tok PulseCore.IndirectionTheoryActions.ATOMIC)
  :named equality_tok_PulseCore.IndirectionTheoryActions.ATOMIC@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (= PulseCore.IndirectionTheoryActions.GHOST@tok PulseCore.IndirectionTheoryActions.GHOST)
  :named equality_tok_PulseCore.IndirectionTheoryActions.GHOST@tok))
; Equation for FStar.GhostSet.disjoint
;;; Fact-ids: Name FStar.GhostSet.disjoint; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(39,4-39,12); use=FStar.GhostSet.fsti(39,4-39,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.disjoint @u0 @x1 @x2 @x3)
     (FStar.GhostSet.equal
      @u0
      @x1
      (FStar.GhostSet.intersect @u0 @x1 @x2 @x3)
      (FStar.GhostSet.empty @u0 @x1)))
    :pattern ((FStar.GhostSet.disjoint @u0 @x1 @x2 @x3))
    :qid equation_FStar.GhostSet.disjoint))
  :named equation_FStar.GhostSet.disjoint))
; Equation for PulseCore.Action.as_action_kind
;;; Fact-ids: Name PulseCore.Action.as_action_kind; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(116,4-116,18); use=PulseCore.Action.fst(116,4-116,18)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.Action.as_action_kind @x0)
     (let ((@lb1 @x0))
      (ite
       (is-PulseCore.Action.Ghost @lb1)
       PulseCore.IndirectionTheoryActions.GHOST@tok
       (ite (is-PulseCore.Action.Atomic @lb1) PulseCore.IndirectionTheoryActions.ATOMIC@tok Tm_unit))))
    :pattern ((PulseCore.Action.as_action_kind @x0))
    :qid equation_PulseCore.Action.as_action_kind))
  :named equation_PulseCore.Action.as_action_kind))
; Equation for PulseCore.Action.emp_inames
;;; Fact-ids: Name PulseCore.Action.emp_inames; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(39,4-39,14); use=PulseCore.Action.fsti(39,4-39,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.Action.fsti(39,4-39,14); use=PulseCore.Action.fsti(39,4-39,14)
     (PulseCore.Action.emp_inames @u0)
     (FStar.GhostSet.empty U_zero PulseCore.IndirectionTheorySep.iref))
    :pattern
     (;; def=PulseCore.Action.fsti(39,4-39,14); use=PulseCore.Action.fsti(39,4-39,14)
      (PulseCore.Action.emp_inames @u0))
    :qid equation_PulseCore.Action.emp_inames))
  :named equation_PulseCore.Action.emp_inames))
; Equation for PulseCore.Action.inames
;;; Fact-ids: Name PulseCore.Action.inames; Namespace PulseCore.Action
(assert
 (! (= PulseCore.Action.inames PulseCore.IndirectionTheorySep.inames)
  :named equation_PulseCore.Action.inames))
; Equation for PulseCore.Action.map_post
;;; Fact-ids: Name PulseCore.Action.map_post; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(128,4-128,12); use=PulseCore.Action.fst(128,4-128,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_abs_9ab6484c26233278ae2ce2624140b792 @x3 @u1 @x5 @x4))
    :pattern ((PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.Action.map_post))
  :named equation_PulseCore.Action.map_post))
; Equation for PulseCore.Action.op_Slash_Bang
;;; Fact-ids: Name PulseCore.Action.op_Slash_Bang; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(47,5-47,7); use=PulseCore.Action.fsti(47,5-47,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.Action.op_Slash_Bang @x0 @x1)
     (FStar.GhostSet.disjoint U_zero PulseCore.IndirectionTheorySep.iref @x0 @x1))
    :pattern ((PulseCore.Action.op_Slash_Bang @x0 @x1))
    :qid equation_PulseCore.Action.op_Slash_Bang))
  :named equation_PulseCore.Action.op_Slash_Bang))
; Equation for PulseCore.Action.thunk
;;; Fact-ids: Name PulseCore.Action.thunk; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(544,4-544,9); use=PulseCore.Action.fst(544,4-544,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.Action.thunk @x0 @x1) @x0)
    :pattern ((PulseCore.Action.thunk @x0 @x1))
    :qid equation_PulseCore.Action.thunk))
  :named equation_PulseCore.Action.thunk))
; Equation for PulseCore.IndirectionTheorySep.inames_ok
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inames_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(270,4-270,13); use=PulseCore.IndirectionTheorySep.fsti(270,4-270,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.inames_ok @x0 @x1)
     (PulseCore.IndirectionTheorySep.hogs_inames_ok @x0 @x1))
    :pattern ((PulseCore.IndirectionTheorySep.inames_ok @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.inames_ok))
  :named equation_PulseCore.IndirectionTheorySep.inames_ok))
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
; Equation for PulseCore.InstantiatedSemantics.slprop
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (= PulseCore.InstantiatedSemantics.slprop PulseCore.IndirectionTheorySep.slprop)
  :named equation_PulseCore.InstantiatedSemantics.slprop))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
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
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(27,5-27,17); use=PulseCore.Action.fsti(27,5-27,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 PulseCore.Action.reifiability)
     (or (is-PulseCore.Action.Ghost @x1) (is-PulseCore.Action.Atomic @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 PulseCore.Action.reifiability))
    :qid fuel_guarded_inversion_PulseCore.Action.reifiability))
  :named fuel_guarded_inversion_PulseCore.Action.reifiability))
; inversion axiom
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fsti(7,5-7,16); use=PulseCore.IndirectionTheoryActions.fsti(7,5-7,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 PulseCore.IndirectionTheoryActions.action_kind)
     (or
      (is-PulseCore.IndirectionTheoryActions.GHOST @x1)
      (is-PulseCore.IndirectionTheoryActions.ATOMIC @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 PulseCore.IndirectionTheoryActions.action_kind))
    :qid fuel_guarded_inversion_PulseCore.IndirectionTheoryActions.action_kind))
  :named fuel_guarded_inversion_PulseCore.IndirectionTheoryActions.action_kind))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name PulseCore.Action.inames; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.inames (Tm_type U_zero))
  :named function_token_typing_PulseCore.Action.inames))
; function token typing
;;; Fact-ids: Name PulseCore.Action.map_post; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(128,4-128,12); use=PulseCore.Action.fst(128,4-128,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (PulseCore.Action.map_post@tok @u0 @u1)
     (Tm_arrow_f968098ec4b7660a41dbdb08425d033d @u0 @u1))
    :pattern ((PulseCore.Action.map_post@tok @u0 @u1))
    :qid function_token_typing_PulseCore.Action.map_post))
  :named function_token_typing_PulseCore.Action.map_post))
; function token typing
;;; Fact-ids: Name PulseCore.Action.thunk; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(544,4-544,9); use=PulseCore.Action.fst(544,4-544,9)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType PulseCore.Action.thunk@tok Tm_arrow_ae92f7088a09737ca7187ca835f45069))
     ;; def=PulseCore.Action.fst(544,4-544,9); use=PulseCore.Action.fst(544,4-544,9)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT PulseCore.Action.thunk@tok @x1) @x2) (PulseCore.Action.thunk @x1 @x2))
       :pattern ((PulseCore.Action.thunk @x1 @x2))
       :qid function_token_typing_PulseCore.Action.thunk.1)))
    :pattern ((ApplyTT @x0 PulseCore.Action.thunk@tok))
    :qid function_token_typing_PulseCore.Action.thunk))
  :named function_token_typing_PulseCore.Action.thunk))
; function token typing
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   PulseCore.InstantiatedSemantics.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.InstantiatedSemantics.slprop))
; haseq for Tm_refine_423b104108dddfa6b2405188c6465aff
;;; Fact-ids: Name PulseCore.Action.exists_equiv; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(385,11-385,49); use=PulseCore.Action.fst(385,11-385,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_423b104108dddfa6b2405188c6465aff @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_423b104108dddfa6b2405188c6465aff @u0 @x1 @x2))))
    :qid haseqTm_refine_423b104108dddfa6b2405188c6465aff))
  :named haseqTm_refine_423b104108dddfa6b2405188c6465aff))
; haseq for Tm_refine_fccee4bf0df29891123b0c1539038bc9
;;; Fact-ids: Name PulseCore.Action.dup_inv; Namespace PulseCore.Action
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_fccee4bf0df29891123b0c1539038bc9))
   (Valid (Prims.hasEq U_zero PulseCore.Action.inames)))
  :named haseqTm_refine_fccee4bf0df29891123b0c1539038bc9))
; interpretation_Tm_abs_7358bb1256b6e64970c6650590cbe31b
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.later_exists; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(211,28-211,31); use=PulseCore.IndirectionTheorySep.fsti(211,28-211,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x1 @u2 @x3) @x0) (ApplyTT @x3 @x0))
    :pattern ((ApplyTT (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_7358bb1256b6e64970c6650590cbe31b))
  :named interpretation_Tm_abs_7358bb1256b6e64970c6650590cbe31b))
; interpretation_Tm_abs_9ab6484c26233278ae2ce2624140b792
;;; Fact-ids: Name PulseCore.Action.map_post; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(129,11-129,21); use=PulseCore.Action.fst(129,11-129,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_9ab6484c26233278ae2ce2624140b792 @x1 @u2 @x3 @x4) @x0)
     (ApplyTT @x3 (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_9ab6484c26233278ae2ce2624140b792 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_9ab6484c26233278ae2ce2624140b792))
  :named interpretation_Tm_abs_9ab6484c26233278ae2ce2624140b792))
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
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.reifiability (Tm_type U_zero))
  :named kinding_PulseCore.Action.reifiability@tok))
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (HasType PulseCore.IndirectionTheoryActions.action_kind (Tm_type U_zero))
  :named kinding_PulseCore.IndirectionTheoryActions.action_kind@tok))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.FunctionalExtensionality.on; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; kinding_Tm_arrow_ae92f7088a09737ca7187ca835f45069
;;; Fact-ids: Name PulseCore.Action.thunk; Namespace PulseCore.Action
(assert
 (! (HasType
   Tm_arrow_ae92f7088a09737ca7187ca835f45069
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_ae92f7088a09737ca7187ca835f45069))
; kinding_Tm_arrow_b99b31520a19c12ff644a19b23356e25
;;; Fact-ids: Name PulseCore.Action.pre_act; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(121,5-125,21); use=PulseCore.Action.fst(125,10-125,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_b99b31520a19c12ff644a19b23356e25))
  :named kinding_Tm_arrow_b99b31520a19c12ff644a19b23356e25))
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
; kinding_Tm_arrow_f968098ec4b7660a41dbdb08425d033d
;;; Fact-ids: Name PulseCore.Action.map_post; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(128,14-128,45); use=PulseCore.Action.fst(128,23-128,45)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_f968098ec4b7660a41dbdb08425d033d @u0 @u1)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_f968098ec4b7660a41dbdb08425d033d @u0 @u1)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_f968098ec4b7660a41dbdb08425d033d))
  :named kinding_Tm_arrow_f968098ec4b7660a41dbdb08425d033d))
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
; Lemma: FStar.GhostSet.disjoint_not_in_both
;;; Fact-ids: Name FStar.GhostSet.disjoint_not_in_both; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(108,14-108,30); use=FStar.GhostSet.fsti(108,14-108,30)
      (Valid
       ;; def=FStar.GhostSet.fsti(108,14-108,30); use=FStar.GhostSet.fsti(108,14-108,30)
       (FStar.GhostSet.disjoint @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(109,13-109,88); use=FStar.GhostSet.fsti(109,13-109,88)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(109,63-109,71); use=FStar.GhostSet.fsti(109,63-109,71)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(109,76-109,87); use=FStar.GhostSet.fsti(109,76-109,87)
        (not
         ;; def=FStar.GhostSet.fsti(109,77-109,87); use=FStar.GhostSet.fsti(109,77-109,87)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3))))
       :pattern ((FStar.GhostSet.mem @u0 @x1 @x4 @x2))
       :pattern ((FStar.GhostSet.mem @u0 @x1 @x4 @x3))
       :qid lemma_FStar.GhostSet.disjoint_not_in_both.1)))
    :pattern ((FStar.GhostSet.disjoint @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.disjoint_not_in_both))
  :named lemma_FStar.GhostSet.disjoint_not_in_both))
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
; Lemma: PulseCore.Action.inames_ok_empty
;;; Fact-ids: Name PulseCore.Action.inames_ok_empty; Namespace PulseCore.Action
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     ;; def=PulseCore.Action.fst(77,11-77,41); use=PulseCore.Action.fst(77,11-77,41)
     (Valid
      ;; def=PulseCore.Action.fst(77,11-77,41); use=PulseCore.Action.fst(77,11-77,41)
      (PulseCore.IndirectionTheorySep.inames_ok
       (FStar.GhostSet.empty U_zero PulseCore.IndirectionTheorySep.iref)
       @x0)))
    :pattern
     ((PulseCore.IndirectionTheorySep.inames_ok
       (FStar.GhostSet.empty U_zero PulseCore.IndirectionTheorySep.iref)
       @x0))
    :qid lemma_PulseCore.Action.inames_ok_empty))
  :named lemma_PulseCore.Action.inames_ok_empty))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.exists_equiv; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(385,11-385,49); use=PulseCore.Action.fst(385,11-385,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_423b104108dddfa6b2405188c6465aff @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Action.fst(385,11-385,49); use=PulseCore.Action.fst(385,11-385,49)
      (=
       (PulseCore.InstantiatedSemantics.op_exists_Star @u2 @x3 @x4)
       (PulseCore.InstantiatedSemantics.op_exists_Star
        @u2
        @x3
        (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x3 @u2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_423b104108dddfa6b2405188c6465aff @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_423b104108dddfa6b2405188c6465aff))
  :named refinement_interpretation_Tm_refine_423b104108dddfa6b2405188c6465aff))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Action.dup_inv; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(51,39-51,60); use=PulseCore.Action.fst(382,2-382,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_fccee4bf0df29891123b0c1539038bc9)
     (and
      (HasTypeFuel @u0 @x1 PulseCore.Action.inames)
      ;; def=PulseCore.Action.fsti(51,49-51,59); use=PulseCore.Action.fst(382,2-382,19)
      (Valid
       ;; def=PulseCore.Action.fsti(51,49-51,59); use=PulseCore.Action.fst(382,2-382,19)
       (PulseCore.Action.op_Slash_Bang @x1 (PulseCore.Action.emp_inames Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_fccee4bf0df29891123b0c1539038bc9))
    :qid refinement_interpretation_Tm_refine_fccee4bf0df29891123b0c1539038bc9))
  :named refinement_interpretation_Tm_refine_fccee4bf0df29891123b0c1539038bc9))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.exists_equiv; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(385,11-385,49); use=PulseCore.Action.fst(385,11-385,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_423b104108dddfa6b2405188c6465aff @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_423b104108dddfa6b2405188c6465aff @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_423b104108dddfa6b2405188c6465aff))
  :named refinement_kinding_Tm_refine_423b104108dddfa6b2405188c6465aff))
; refinement kinding
;;; Fact-ids: Name PulseCore.Action.dup_inv; Namespace PulseCore.Action
(assert
 (! (HasType Tm_refine_fccee4bf0df29891123b0c1539038bc9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fccee4bf0df29891123b0c1539038bc9))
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
;;; Fact-ids: Name PulseCore.Action.map_post; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(128,4-128,12); use=PulseCore.Action.fst(128,4-128,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=PulseCore.Action.fst(128,4-128,12); use=PulseCore.Action.fst(128,4-128,12)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.Action.map_post@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.Action.map_post@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_PulseCore.Action.map_post.1))
    :pattern ((PulseCore.Action.map_post@tok @u0 @u1))
    :qid token_correspondence_PulseCore.Action.map_post))
  :named token_correspondence_PulseCore.Action.map_post))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Action.thunk; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(544,4-544,9); use=PulseCore.Action.fst(544,4-544,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT PulseCore.Action.thunk@tok @x0) @x1) (PulseCore.Action.thunk @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.Action.thunk@tok @x0) @x1))
    :qid token_correspondence_PulseCore.Action.thunk))
  :named token_correspondence_PulseCore.Action.thunk))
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
;;; Fact-ids: Name FStar.GhostSet.disjoint; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(39,4-39,12); use=FStar.GhostSet.fsti(39,4-39,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.disjoint @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.GhostSet.disjoint @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.disjoint))
  :named typing_FStar.GhostSet.disjoint))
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
;;; Fact-ids: Name PulseCore.Action.as_action_kind; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(116,4-116,18); use=PulseCore.Action.fst(116,4-116,18)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Action.reifiability)
     (HasType (PulseCore.Action.as_action_kind @x0) PulseCore.IndirectionTheoryActions.action_kind))
    :pattern ((PulseCore.Action.as_action_kind @x0))
    :qid typing_PulseCore.Action.as_action_kind))
  :named typing_PulseCore.Action.as_action_kind))
; free var typing
;;; Fact-ids: Name PulseCore.Action.emp_inames; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(39,4-39,14); use=PulseCore.Action.fsti(39,4-39,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.Action.emp_inames @u0) PulseCore.Action.inames)
    :pattern ((PulseCore.Action.emp_inames @u0))
    :qid typing_PulseCore.Action.emp_inames))
  :named typing_PulseCore.Action.emp_inames))
; free var typing
;;; Fact-ids: Name PulseCore.Action.inames; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.inames (Tm_type U_zero)) :named typing_PulseCore.Action.inames))
; free var typing
;;; Fact-ids: Name PulseCore.Action.map_post; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(128,4-128,12); use=PulseCore.Action.fst(128,4-128,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x2 @u1 @u0))
      (HasType @x5 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x2 @u0)))
     (HasType
      (PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x3 @u1)))
    :pattern ((PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Action.map_post))
  :named typing_PulseCore.Action.map_post))
; free var typing
;;; Fact-ids: Name PulseCore.Action.op_Slash_Bang; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fsti(47,5-47,7); use=PulseCore.Action.fsti(47,5-47,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 PulseCore.Action.inames) (HasType @x1 PulseCore.Action.inames))
     (HasType (PulseCore.Action.op_Slash_Bang @x0 @x1) Prims.prop))
    :pattern ((PulseCore.Action.op_Slash_Bang @x0 @x1))
    :qid typing_PulseCore.Action.op_Slash_Bang))
  :named typing_PulseCore.Action.op_Slash_Bang))
; free var typing
;;; Fact-ids: Name PulseCore.Action.thunk; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(544,4-544,9); use=PulseCore.Action.fst(544,4-544,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 PulseCore.InstantiatedSemantics.slprop) (HasType @x1 Prims.unit))
     (HasType (PulseCore.Action.thunk @x0 @x1) PulseCore.InstantiatedSemantics.slprop))
    :pattern ((PulseCore.Action.thunk @x0 @x1))
    :qid typing_PulseCore.Action.thunk))
  :named typing_PulseCore.Action.thunk))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.uu___is_ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fsti(9,2-9,8); use=PulseCore.IndirectionTheoryActions.fsti(9,2-9,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheoryActions.action_kind)
     (HasType (PulseCore.IndirectionTheoryActions.uu___is_ATOMIC @x0) Prims.bool))
    :pattern ((PulseCore.IndirectionTheoryActions.uu___is_ATOMIC @x0))
    :qid typing_PulseCore.IndirectionTheoryActions.uu___is_ATOMIC))
  :named typing_PulseCore.IndirectionTheoryActions.uu___is_ATOMIC))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.uu___is_GHOST; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fsti(8,2-8,7); use=PulseCore.IndirectionTheoryActions.fsti(8,2-8,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheoryActions.action_kind)
     (HasType (PulseCore.IndirectionTheoryActions.uu___is_GHOST @x0) Prims.bool))
    :pattern ((PulseCore.IndirectionTheoryActions.uu___is_GHOST @x0))
    :qid typing_PulseCore.IndirectionTheoryActions.uu___is_GHOST))
  :named typing_PulseCore.IndirectionTheoryActions.uu___is_GHOST))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.hogs_inames_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(269,4-269,18); use=PulseCore.IndirectionTheorySep.fsti(269,4-269,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.inames)
      (HasType @x1 PulseCore.IndirectionTheorySep.mem))
     (HasType (PulseCore.IndirectionTheorySep.hogs_inames_ok @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.hogs_inames_ok @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.hogs_inames_ok))
  :named typing_PulseCore.IndirectionTheorySep.hogs_inames_ok))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.inames_ok; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(270,4-270,13); use=PulseCore.IndirectionTheorySep.fsti(270,4-270,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.inames)
      (HasType @x1 PulseCore.IndirectionTheorySep.mem))
     (HasType (PulseCore.IndirectionTheorySep.inames_ok @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.inames_ok @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.inames_ok))
  :named typing_PulseCore.IndirectionTheorySep.inames_ok))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.is_ghost_action; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(42,4-42,19); use=PulseCore.IndirectionTheorySep.fsti(42,4-42,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.mem)
      (HasType @x1 PulseCore.IndirectionTheorySep.mem))
     (HasType (PulseCore.IndirectionTheorySep.is_ghost_action @x0 @x1) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.is_ghost_action @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.is_ghost_action))
  :named typing_PulseCore.IndirectionTheorySep.is_ghost_action))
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
;;; Fact-ids: Name PulseCore.InstantiatedSemantics.slprop; Namespace PulseCore.InstantiatedSemantics
(assert
 (! (HasType
   PulseCore.InstantiatedSemantics.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.InstantiatedSemantics.slprop))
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
; typing_Tm_abs_9ab6484c26233278ae2ce2624140b792
;;; Fact-ids: Name PulseCore.Action.map_post; Namespace PulseCore.Action
(assert
 (! ;; def=PulseCore.Action.fst(129,11-129,21); use=PulseCore.Action.fst(129,11-129,21)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_9ab6484c26233278ae2ce2624140b792 @x0 @u1 @x2 @x3)
     (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 @u1))
    :pattern ((Tm_abs_9ab6484c26233278ae2ce2624140b792 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_9ab6484c26233278ae2ce2624140b792))
  :named typing_Tm_abs_9ab6484c26233278ae2ce2624140b792))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.Atomic@tok PulseCore.Action.reifiability)
  :named typing_tok_PulseCore.Action.Atomic@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Action.reifiability; Namespace PulseCore.Action; Name PulseCore.Action.Ghost; Namespace PulseCore.Action; Name PulseCore.Action.Atomic; Namespace PulseCore.Action
(assert
 (! (HasType PulseCore.Action.Ghost@tok PulseCore.Action.reifiability)
  :named typing_tok_PulseCore.Action.Ghost@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (HasType
   PulseCore.IndirectionTheoryActions.ATOMIC@tok
   PulseCore.IndirectionTheoryActions.action_kind)
  :named typing_tok_PulseCore.IndirectionTheoryActions.ATOMIC@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.IndirectionTheoryActions.action_kind; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.GHOST; Namespace PulseCore.IndirectionTheoryActions; Name PulseCore.IndirectionTheoryActions.ATOMIC; Namespace PulseCore.IndirectionTheoryActions
(assert
 (! (HasType
   PulseCore.IndirectionTheoryActions.GHOST@tok
   PulseCore.IndirectionTheoryActions.action_kind)
  :named typing_tok_PulseCore.IndirectionTheoryActions.GHOST@tok))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)








; _: a' -> unit
(declare-fun Tm_arrow_a81c5c38338876965452e63054bff052 (Term) Term)
; kinding_Tm_arrow_a81c5c38338876965452e63054bff052
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fst(138,2-547,10); use=PulseCore.Action.fst(138,19-552,35)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_a81c5c38338876965452e63054bff052 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_a81c5c38338876965452e63054bff052 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_a81c5c38338876965452e63054bff052))
  :named kinding_Tm_arrow_a81c5c38338876965452e63054bff052))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fst(138,2-547,10); use=PulseCore.Action.fst(138,19-552,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a81c5c38338876965452e63054bff052 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a81c5c38338876965452e63054bff052 @x2)))
    :qid PulseCore.Action_pre_typing_Tm_arrow_a81c5c38338876965452e63054bff052))
  :named PulseCore.Action_pre_typing_Tm_arrow_a81c5c38338876965452e63054bff052))
; interpretation_Tm_arrow_a81c5c38338876965452e63054bff052
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Action.fst(138,2-547,10); use=PulseCore.Action.fst(138,19-552,35)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a81c5c38338876965452e63054bff052 @x1))
     (and
      ;; def=PulseCore.Action.fst(138,2-547,10); use=PulseCore.Action.fst(138,19-552,35)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.unit))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Action_interpretation_Tm_arrow_a81c5c38338876965452e63054bff052.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a81c5c38338876965452e63054bff052 @x1)))
    :qid PulseCore.Action_interpretation_Tm_arrow_a81c5c38338876965452e63054bff052))
  :named PulseCore.Action_interpretation_Tm_arrow_a81c5c38338876965452e63054bff052))

(declare-fun Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.Action.fst(552,22-552,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c))
  :named refinement_kinding_Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.Action.fst(552,22-552,39)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.full_mem)
      ;; def=PulseCore.IndirectionTheoryActions.fsti(20,8-20,22); use=PulseCore.Action.fst(552,22-552,39)
      (>= (BoxInt_proj_0 (PulseCore.IndirectionTheorySep.budget @x1)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=PulseCore.IndirectionTheoryActions.fsti(20,26-20,56); use=PulseCore.Action.fst(552,22-552,39)
      (implies
       ;; def=PulseCore.IndirectionTheoryActions.fsti(20,27-20,37); use=PulseCore.Action.fst(552,22-552,39)
       (BoxBool_proj_0
        (PulseCore.IndirectionTheoryActions.uu___is_ATOMIC
         (PulseCore.Action.as_action_kind PulseCore.Action.Ghost@tok)))
       ;; def=PulseCore.IndirectionTheoryActions.fsti(20,42-20,55); use=PulseCore.Action.fst(552,22-552,39)
       (> (BoxInt_proj_0 (PulseCore.IndirectionTheorySep.budget @x1)) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=PulseCore.IndirectionTheoryActions.fsti(21,8-21,27); use=PulseCore.Action.fst(552,22-552,39)
      (Valid
       ;; def=PulseCore.IndirectionTheoryActions.fsti(21,8-21,27); use=PulseCore.Action.fst(552,22-552,39)
       (PulseCore.IndirectionTheorySep.inames_ok @x3 @x1))
      ;; def=PulseCore.IndirectionTheoryActions.fsti(22,8-22,71); use=PulseCore.Action.fst(552,22-552,39)
      (Valid
       ;; def=PulseCore.IndirectionTheoryActions.fsti(22,8-22,71); use=PulseCore.Action.fst(552,22-552,39)
       (ApplyTT
        (ApplyTT
         PulseCore.IndirectionTheorySep.interp@tok
         (PulseCore.IndirectionTheorySep.star
          (PulseCore.IndirectionTheorySep.star (ApplyTT @x4 (FStar.Ghost.reveal @u2 @x5 @x6)) @x7)
          (PulseCore.IndirectionTheorySep.mem_invariant @x3 @x1)))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c))
  :named refinement_interpretation_Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c))
; haseq for Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.Action.fst(552,22-552,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       PulseCore.IndirectionTheorySep.full_mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c))
  :named haseqTm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Action.map_post@tok @u0 @u1) @x2) @x3) @x4) @x5))
    :pattern ((PulseCore.Action.map_post @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_126db355f9027f2bda909cf254422f8f))
  :named @kick_partial_app_126db355f9027f2bda909cf254422f8f))






; Encoding query formula : forall (a: Type) (p: (_: a -> PulseCore.InstantiatedSemantics.slprop)) (x: FStar.Ghost.erased a).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash ((exists . p) == (exists* (x: a). p x)))
;     (any_result: Prims.squash ((exists . p) == (exists* (x: a). p x)))
;     (ictx: (is: PulseCore.Action.inames{is /! PulseCore.Action.emp_inames} <: Type0))
;     (a': Type)
;     (f: (_: a' -> Prims.unit))
;     (frame: PulseCore.IndirectionTheorySep.slprop)
;     (s0:
;     PulseCore.IndirectionTheorySep.full_mem
;       { PulseCore.IndirectionTheorySep.budget s0 >= 0 /\
;         (ATOMIC? (PulseCore.Action.as_action_kind PulseCore.Action.Ghost) ==>
;           PulseCore.IndirectionTheorySep.budget s0 > 0) /\
;         PulseCore.IndirectionTheorySep.inames_ok ictx s0 /\
;         PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.star
;                   (p x)
;                   frame)
;               (PulseCore.IndirectionTheorySep.mem_invariant ictx s0))
;           s0 })
;     (res: a' & PulseCore.IndirectionTheorySep.full_mem).
;     PulseCore.IndirectionTheorySep.budget s0 - PulseCore.IndirectionTheorySep.budget res._2 <= 1 /\
;     (GHOST? (PulseCore.Action.as_action_kind PulseCore.Action.Ghost) ==>
;       PulseCore.IndirectionTheorySep.is_ghost_action s0 res._2 /\
;       PulseCore.IndirectionTheorySep.budget s0 == PulseCore.IndirectionTheorySep.budget res._2) /\
;     PulseCore.IndirectionTheorySep.inames_ok ictx res._2 /\
;     PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.star
;               (PulseCore.Action.map_post f (PulseCore.Action.thunk (exists . p)) res._1)
;               frame)
;           (PulseCore.IndirectionTheorySep.mem_invariant ictx res._2))
;       res._2 <==>
;     PulseCore.IndirectionTheorySep.budget s0 - PulseCore.IndirectionTheorySep.budget res._2 <= 1 /\
;     (GHOST? (PulseCore.Action.as_action_kind PulseCore.Action.Ghost) ==>
;       PulseCore.IndirectionTheorySep.is_ghost_action s0 res._2 /\
;       PulseCore.IndirectionTheorySep.budget s0 == PulseCore.IndirectionTheorySep.budget res._2) /\
;     PulseCore.IndirectionTheorySep.inames_ok ictx res._2 /\
;     PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.star
;               (PulseCore.Action.map_post f (PulseCore.Action.thunk (exists* (x: a). p x)) res._1)
;               frame)
;           (PulseCore.IndirectionTheorySep.mem_invariant ictx res._2))
;       res._2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intro_exists''’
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
       (HasType @x1 (Tm_arrow_b99b31520a19c12ff644a19b23356e25 @x0 a))
       (HasType @x2 (FStar.Ghost.erased a @x0)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Action.fst(552,2-552,39)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_423b104108dddfa6b2405188c6465aff a @x0 @x1))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Action.fst(552,2-552,39)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_423b104108dddfa6b2405188c6465aff a @x0 @x1))
            ;; def=PulseCore.Action.fst(552,22-552,39); use=PulseCore.Action.fst(552,22-552,39)
            (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
             (! (implies
               (and
                (HasType @x5 Tm_refine_fccee4bf0df29891123b0c1539038bc9)
                (HasType @x6 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
                (HasType @x7 (Tm_arrow_a81c5c38338876965452e63054bff052 @x6))
                (HasType @x8 PulseCore.IndirectionTheorySep.slprop)
                (HasType @x9 (Tm_refine_2f8ac9e7fb59011ef07b003d34ac0f6c a @x5 @x1 @x0 @x2 @x8))
                (HasType
                 @x10
                 (FStar.Pervasives.Native.tuple2
                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                  @x6
                  PulseCore.IndirectionTheorySep.full_mem)))
               ;; def=PulseCore.IndirectionTheoryActions.fsti(24,8-27,74); use=PulseCore.Action.fst(552,22-552,39)
               (or
                label_1
                ;; def=PulseCore.IndirectionTheoryActions.fsti(24,8-27,74); use=PulseCore.Action.fst(552,22-552,39)
                (iff
                 ;; def=PulseCore.IndirectionTheoryActions.fsti(24,8-27,74); use=PulseCore.Action.fst(552,22-552,39)
                 (and
                  ;; def=PulseCore.IndirectionTheoryActions.fsti(24,8-24,34); use=PulseCore.Action.fst(552,22-552,39)
                  (<=
                   (BoxInt_proj_0
                    (Prims.op_Subtraction
                     (PulseCore.IndirectionTheorySep.budget @x9)
                     (PulseCore.IndirectionTheorySep.budget
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x6
                       PulseCore.IndirectionTheorySep.full_mem
                       @x10))))
                   (BoxInt_proj_0 (BoxInt 1)))
                  ;; def=PulseCore.IndirectionTheoryActions.fsti(25,8-25,71); use=PulseCore.Action.fst(552,22-552,39)
                  (implies
                   ;; def=PulseCore.IndirectionTheoryActions.fsti(25,9-25,18); use=PulseCore.Action.fst(552,22-552,39)
                   (BoxBool_proj_0
                    (PulseCore.IndirectionTheoryActions.uu___is_GHOST
                     (PulseCore.Action.as_action_kind PulseCore.Action.Ghost@tok)))
                   ;; def=PulseCore.IndirectionTheoryActions.fsti(25,23-25,70); use=PulseCore.Action.fst(552,22-552,39)
                   (and
                    ;; def=PulseCore.IndirectionTheoryActions.fsti(25,23-25,44); use=PulseCore.Action.fst(552,22-552,39)
                    (Valid
                     ;; def=PulseCore.IndirectionTheoryActions.fsti(25,23-25,44); use=PulseCore.Action.fst(552,22-552,39)
                     (PulseCore.IndirectionTheorySep.is_ghost_action
                      @x9
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x6
                       PulseCore.IndirectionTheorySep.full_mem
                       @x10)))
                    ;; def=PulseCore.IndirectionTheoryActions.fsti(25,48-25,70); use=PulseCore.Action.fst(552,22-552,39)
                    (=
                     (PulseCore.IndirectionTheorySep.budget @x9)
                     (PulseCore.IndirectionTheorySep.budget
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x6
                       PulseCore.IndirectionTheorySep.full_mem
                       @x10)))))
                  ;; def=PulseCore.IndirectionTheoryActions.fsti(26,8-26,27); use=PulseCore.Action.fst(552,22-552,39)
                  (Valid
                   ;; def=PulseCore.IndirectionTheoryActions.fsti(26,8-26,27); use=PulseCore.Action.fst(552,22-552,39)
                   (PulseCore.IndirectionTheorySep.inames_ok
                    @x5
                    (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     @x6
                     PulseCore.IndirectionTheorySep.full_mem
                     @x10)))
                  ;; def=PulseCore.IndirectionTheoryActions.fsti(27,8-27,74); use=PulseCore.Action.fst(552,22-552,39)
                  (Valid
                   ;; def=PulseCore.IndirectionTheoryActions.fsti(27,8-27,74); use=PulseCore.Action.fst(552,22-552,39)
                   (ApplyTT
                    (ApplyTT
                     PulseCore.IndirectionTheorySep.interp@tok
                     (PulseCore.IndirectionTheorySep.star
                      (PulseCore.IndirectionTheorySep.star
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (PulseCore.Action.map_post@tok
                             U_zero
                             (U_succ (U_succ (U_succ (U_succ U_zero)))))
                            Prims.unit)
                           @x6)
                          @x7)
                         (ApplyTT
                          PulseCore.Action.thunk@tok
                          (PulseCore.InstantiatedSemantics.op_exists_Star a @x0 @x1)))
                        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                         @x6
                         PulseCore.IndirectionTheorySep.full_mem
                         @x10))
                       @x8)
                      (PulseCore.IndirectionTheorySep.mem_invariant
                       @x5
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                        @x6
                        PulseCore.IndirectionTheorySep.full_mem
                        @x10))))
                    (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     @x6
                     PulseCore.IndirectionTheorySep.full_mem
                     @x10))))
                 ;; def=PulseCore.IndirectionTheoryActions.fsti(24,8-27,74); use=PulseCore.Action.fst(552,22-552,39)
                 (and
                  ;; def=PulseCore.IndirectionTheoryActions.fsti(24,8-24,34); use=PulseCore.Action.fst(552,22-552,39)
                  (<=
                   (BoxInt_proj_0
                    (Prims.op_Subtraction
                     (PulseCore.IndirectionTheorySep.budget @x9)
                     (PulseCore.IndirectionTheorySep.budget
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x6
                       PulseCore.IndirectionTheorySep.full_mem
                       @x10))))
                   (BoxInt_proj_0 (BoxInt 1)))
                  ;; def=PulseCore.IndirectionTheoryActions.fsti(25,8-25,71); use=PulseCore.Action.fst(552,22-552,39)
                  (implies
                   ;; def=PulseCore.IndirectionTheoryActions.fsti(25,9-25,18); use=PulseCore.Action.fst(552,22-552,39)
                   (BoxBool_proj_0
                    (PulseCore.IndirectionTheoryActions.uu___is_GHOST
                     (PulseCore.Action.as_action_kind PulseCore.Action.Ghost@tok)))
                   ;; def=PulseCore.IndirectionTheoryActions.fsti(25,23-25,70); use=PulseCore.Action.fst(552,22-552,39)
                   (and
                    ;; def=PulseCore.IndirectionTheoryActions.fsti(25,23-25,44); use=PulseCore.Action.fst(552,22-552,39)
                    (Valid
                     ;; def=PulseCore.IndirectionTheoryActions.fsti(25,23-25,44); use=PulseCore.Action.fst(552,22-552,39)
                     (PulseCore.IndirectionTheorySep.is_ghost_action
                      @x9
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x6
                       PulseCore.IndirectionTheorySep.full_mem
                       @x10)))
                    ;; def=PulseCore.IndirectionTheoryActions.fsti(25,48-25,70); use=PulseCore.Action.fst(552,22-552,39)
                    (=
                     (PulseCore.IndirectionTheorySep.budget @x9)
                     (PulseCore.IndirectionTheorySep.budget
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x6
                       PulseCore.IndirectionTheorySep.full_mem
                       @x10)))))
                  ;; def=PulseCore.IndirectionTheoryActions.fsti(26,8-26,27); use=PulseCore.Action.fst(552,22-552,39)
                  (Valid
                   ;; def=PulseCore.IndirectionTheoryActions.fsti(26,8-26,27); use=PulseCore.Action.fst(552,22-552,39)
                   (PulseCore.IndirectionTheorySep.inames_ok
                    @x5
                    (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     @x6
                     PulseCore.IndirectionTheorySep.full_mem
                     @x10)))
                  ;; def=PulseCore.IndirectionTheoryActions.fsti(27,8-27,74); use=PulseCore.Action.fst(552,22-552,39)
                  (Valid
                   ;; def=PulseCore.IndirectionTheoryActions.fsti(27,8-27,74); use=PulseCore.Action.fst(552,22-552,39)
                   (ApplyTT
                    (ApplyTT
                     PulseCore.IndirectionTheorySep.interp@tok
                     (PulseCore.IndirectionTheorySep.star
                      (PulseCore.IndirectionTheorySep.star
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (PulseCore.Action.map_post@tok
                             U_zero
                             (U_succ (U_succ (U_succ (U_succ U_zero)))))
                            Prims.unit)
                           @x6)
                          @x7)
                         (ApplyTT
                          PulseCore.Action.thunk@tok
                          (PulseCore.InstantiatedSemantics.op_exists_Star
                           a
                           @x0
                           (Tm_abs_7358bb1256b6e64970c6650590cbe31b @x0 a @x1))))
                        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                         @x6
                         PulseCore.IndirectionTheorySep.full_mem
                         @x10))
                       @x8)
                      (PulseCore.IndirectionTheorySep.mem_invariant
                       @x5
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                        @x6
                        PulseCore.IndirectionTheorySep.full_mem
                        @x10))))
                    (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     @x6
                     PulseCore.IndirectionTheorySep.full_mem
                     @x10)))))))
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

; QUERY ID: (PulseCore.Action.intro_exists'', 1)
; STATUS: unsat
