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

(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
(declare-fun FStar.Nonempty.nonempty_intro (Universe Term Term) Term)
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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.stt_ghost (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Trade.trade_elim_t (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Trade.trade_f (Term Term Term Term) Term)
(declare-fun Tm_abs_9529a96e97d1e8aeea35a053a245280b (Term) Term)
; _: unit -> trade_f hyp concl
(declare-fun Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e (Term Term Term Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; interpretation_Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e
;;; Fact-ids: Name Pulse.Lib.Trade.trade_elim_t; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(24,2-24,38); use=Pulse.Lib.Trade.fst(24,2-24,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Trade.fst(24,2-24,38); use=Pulse.Lib.Trade.fst(24,2-24,38)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType (ApplyTT @x0 @x5) (Pulse.Lib.Trade.trade_f @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e))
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
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; Equation for Pulse.Lib.Trade.trade_elim_t
;;; Fact-ids: Name Pulse.Lib.Trade.trade_elim_t; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(23,4-23,16); use=Pulse.Lib.Trade.fst(23,4-23,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Trade.trade_elim_t @x0 @x1 @x2 @x3)
     (Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e @x0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Trade.trade_elim_t @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Trade.trade_elim_t))
  :named equation_Pulse.Lib.Trade.trade_elim_t))
; Equation for Pulse.Lib.Trade.trade_f
;;; Fact-ids: Name Pulse.Lib.Trade.trade_f; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fsti(26,4-26,11); use=Pulse.Lib.Trade.fsti(26,4-26,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Trade.trade_f @x0 @x1 @x2 @x3)
     (Pulse.Lib.Core.stt_ghost
      U_zero
      Prims.unit
      @x0
      (Pulse.Lib.Core.op_Star_Star @x2 @x1)
      (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x3)))
    :pattern ((Pulse.Lib.Trade.trade_f @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Trade.trade_f))
  :named equation_Pulse.Lib.Trade.trade_f))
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
; interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(563,19-563,23); use=Pulse.Lib.Core.fsti(564,46-564,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x1) @x0) @x1)
    :pattern ((ApplyTT (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x1) @x0))
    :qid interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b))
  :named interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b))
; kinding_Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e
;;; Fact-ids: Name Pulse.Lib.Trade.trade_elim_t; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(24,2-24,38); use=Pulse.Lib.Trade.fst(24,2-24,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e))
  :named kinding_Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e))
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
; kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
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
;;; Fact-ids: Name FStar.Nonempty.nonempty_intro; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(20,4-20,18); use=FStar.Nonempty.fsti(20,4-20,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType
      (FStar.Nonempty.nonempty_intro @u0 @x1 @x2)
      (Prims.squash (FStar.Nonempty.nonempty @u0 @x1))))
    :pattern ((FStar.Nonempty.nonempty_intro @u0 @x1 @x2))
    :qid typing_FStar.Nonempty.nonempty_intro))
  :named typing_FStar.Nonempty.nonempty_intro))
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
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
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
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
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
;;; Fact-ids: Name Pulse.Lib.Trade.trade_elim_t; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(23,4-23,16); use=Pulse.Lib.Trade.fst(23,4-23,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.inames)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop)
      (HasType @x3 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Trade.trade_elim_t @x0 @x1 @x2 @x3)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Trade.trade_elim_t @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Trade.trade_elim_t))
  :named typing_Pulse.Lib.Trade.trade_elim_t))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Trade.trade_f; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fsti(26,4-26,11); use=Pulse.Lib.Trade.fsti(26,4-26,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.inames)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop)
      (HasType @x3 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Trade.trade_f @x0 @x1 @x2 @x3)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Trade.trade_f @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Trade.trade_f))
  :named typing_Pulse.Lib.Trade.trade_f))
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

(declare-fun Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(41,18-41,59); use=Pulse.Lib.Trade.fst(41,2-41,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c))
  :named refinement_kinding_Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(41,18-41,59); use=Pulse.Lib.Trade.fst(41,2-41,59)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.fst(41,18-41,59); use=Pulse.Lib.Trade.fst(41,2-41,59)
      (=
       @x2
       (FStar.Nonempty.nonempty_intro
        (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (Pulse.Lib.Trade.trade_elim_t @x3 @x4 @x5 @x6)
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c))
  :named refinement_interpretation_Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c))
; haseq for Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(41,18-41,59); use=Pulse.Lib.Trade.fst(41,2-41,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c))
  :named haseqTm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (extra: Pulse.Lib.Core.slprop)
;   (f_elim: (_: Prims.unit -> Pulse.Lib.Trade.trade_f hyp concl))
;   (__: Prims.squash (FStar.Nonempty.nonempty (Pulse.Lib.Trade.trade_elim_t is hyp extra concl)))
;   (__: Prims.squash (__ == FStar.Nonempty.nonempty_intro f_elim)).
;   FStar.Nonempty.nonempty (Pulse.Lib.Trade.trade_elim_t is hyp extra concl)
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(42,2-42,45): check_assert
; @Pulse.Lib.Trade.fst(42,2-42,45): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.fst(41,2-44,28): check_bind
; @Pulse.Lib.Trade.fst(41,2-44,28): Tm_Bind
; @Pulse.Lib.Trade.fst(41,2-44,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.intro_trade] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e @x0 @x1 @x3 @x2))
       (HasType
        @x5
        (Prims.squash
         (FStar.Nonempty.nonempty
          (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
          (Pulse.Lib.Trade.trade_elim_t @x0 @x1 @x3 @x2))))
       (HasType @x6 (Tm_refine_a354c8d0cf6ffb3e5524c6cb6b1c4e4c @x5 @x0 @x1 @x3 @x2 @x4)))
      ;; def=Pulse.Lib.Trade.fst(23,4-42,44); use=Pulse.Lib.Trade.fst(27,8-42,44)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(23,4-42,44); use=Pulse.Lib.Trade.fst(27,8-42,44)
       (Valid
        ;; def=Pulse.Lib.Trade.fst(23,4-42,44); use=Pulse.Lib.Trade.fst(27,8-42,44)
        (FStar.Nonempty.nonempty
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (Pulse.Lib.Trade.trade_elim_t @x0 @x1 @x3 @x2)))))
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

; QUERY ID: (Pulse.Lib.Trade.intro_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.subset (Universe Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
; Constructor
(declare-fun Pulse.Class.Introducable.Mkintroducable (Universe Term Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Class.Introducable.Mkintroducable_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Class.Introducable.Mkintroducable_@concl (Term) Term)
; Projector
(declare-fun Pulse.Class.Introducable.Mkintroducable_@extra (Term) Term)
; Projector
(declare-fun Pulse.Class.Introducable.Mkintroducable_@intro_aux (Term) Term)
; Projector
(declare-fun Pulse.Class.Introducable.Mkintroducable_@is (Term) Term)
; Projector
(declare-fun Pulse.Class.Introducable.Mkintroducable_@t (Term) Term)
; Constructor
(declare-fun Pulse.Class.Introducable.introducable (Universe Term Term Term Term) Term)
; token
(declare-fun Pulse.Class.Introducable.introducable@tok (Universe) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.inames_subset (Term Term) Term)
(declare-fun Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 (Term Universe Term Term) Term)
; _: t   -> ghost fn        requires extra        opens is        ensures concl
(declare-fun Tm_arrow_77f5878d8d1dde128104bea1189c8927 (Term Term Term Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; Discriminator definition
(define-fun is-Pulse.Class.Introducable.Mkintroducable ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 112)
  (=
   __@x0
   (Pulse.Class.Introducable.Mkintroducable
    (Pulse.Class.Introducable.Mkintroducable_@0 __@x0)
    (Pulse.Class.Introducable.Mkintroducable_@is __@x0)
    (Pulse.Class.Introducable.Mkintroducable_@extra __@x0)
    (Pulse.Class.Introducable.Mkintroducable_@concl __@x0)
    (Pulse.Class.Introducable.Mkintroducable_@t __@x0)
    (Pulse.Class.Introducable.Mkintroducable_@intro_aux __@x0)))))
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
; interpretation_Tm_arrow_77f5878d8d1dde128104bea1189c8927
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,65-24,59); use=Pulse.Class.Introducable.fst(24,14-24,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_77f5878d8d1dde128104bea1189c8927 @x1 @x2 @x3 @x4 @u5))
     (and
      ;; def=Pulse.Class.Introducable.fst(23,65-24,59); use=Pulse.Class.Introducable.fst(24,14-24,59)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x2
           @x3
           (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x4))))
        :pattern ((ApplyTT @x0 @x6))
        :qid Pulse.Class.Introducable_interpretation_Tm_arrow_77f5878d8d1dde128104bea1189c8927.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_77f5878d8d1dde128104bea1189c8927 @x1 @x2 @x3 @x4 @u5)))
    :qid Pulse.Class.Introducable_interpretation_Tm_arrow_77f5878d8d1dde128104bea1189c8927))
  :named Pulse.Class.Introducable_interpretation_Tm_arrow_77f5878d8d1dde128104bea1189c8927))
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
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 112 (Term_constr_id (Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Pulse.Class.Introducable.Mkintroducable))
  :named constructor_distinct_Pulse.Class.Introducable.Mkintroducable))
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 101 (Term_constr_id (Pulse.Class.Introducable.introducable @u0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Class.Introducable.introducable @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.Class.Introducable.introducable))
  :named constructor_distinct_Pulse.Class.Introducable.introducable))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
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
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.Introducable.Mkintroducable @u1 @x2 @x3 @x4 @x5 @x6)
      (Pulse.Class.Introducable.introducable @u1 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x7 Pulse.Lib.Core.inames)
      (HasTypeFuel @u0 @x8 Pulse.Lib.Core.slprop)
      (HasTypeFuel @u0 @x9 Pulse.Lib.Core.slprop)
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_77f5878d8d1dde128104bea1189c8927 @x10 @x7 @x8 @x9 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.Introducable.Mkintroducable @u1 @x2 @x3 @x4 @x5 @x6)
       (Pulse.Class.Introducable.introducable @u1 @x7 @x8 @x9 @x10)))
    :qid data_elim_Pulse.Class.Introducable.Mkintroducable))
  :named data_elim_Pulse.Class.Introducable.Mkintroducable))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 Pulse.Lib.Core.inames)
      (HasTypeFuel @u0 @x3 Pulse.Lib.Core.slprop)
      (HasTypeFuel @u0 @x4 Pulse.Lib.Core.slprop)
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_77f5878d8d1dde128104bea1189c8927 @x5 @x2 @x3 @x4 @u1)))
     (HasTypeFuel
      @u0
      (Pulse.Class.Introducable.Mkintroducable @u1 @x2 @x3 @x4 @x5 @x6)
      (Pulse.Class.Introducable.introducable @u1 @x2 @x3 @x4 @x5)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Class.Introducable.Mkintroducable @u1 @x2 @x3 @x4 @x5 @x6)
       (Pulse.Class.Introducable.introducable @u1 @x2 @x3 @x4 @x5)))
    :qid data_typing_intro_Pulse.Class.Introducable.Mkintroducable@tok))
  :named data_typing_intro_Pulse.Class.Introducable.Mkintroducable@tok))
; Equation for FStar.GhostSet.subset
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.subset @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.GhostSet.subset))
  :named defn_equation_FStar.GhostSet.subset))
; Equation for FStar.GhostSet.subset
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.GhostSet.subset @u0 @x1 @x2 @x3))
     ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(43,62-43,70); use=FStar.GhostSet.fsti(43,62-43,70)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(43,75-43,83); use=FStar.GhostSet.fsti(43,75-43,83)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid equation_FStar.GhostSet.subset.1)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid equation_FStar.GhostSet.subset))
  :named equation_FStar.GhostSet.subset))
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
; Equation for Pulse.Lib.Core.inames_subset
;;; Fact-ids: Name Pulse.Lib.Core.inames_subset; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(187,4-187,17); use=Pulse.Lib.Core.fsti(187,4-187,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.inames_subset @x0 @x1)
     (FStar.GhostSet.subset U_zero Pulse.Lib.Core.iname @x0 @x1))
    :pattern ((Pulse.Lib.Core.inames_subset @x0 @x1))
    :qid equation_Pulse.Lib.Core.inames_subset))
  :named equation_Pulse.Lib.Core.inames_subset))
; fresh token
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (Pulse.Class.Introducable.introducable@tok @u0)))
    :pattern ((Pulse.Class.Introducable.introducable@tok @u0))
    :qid fresh_token_Pulse.Class.Introducable.introducable@tok))
  :named fresh_token_Pulse.Class.Introducable.introducable@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Class.Introducable.introducable @u2 @x3 @x4 @x5 @x6))
     (and
      (is-Pulse.Class.Introducable.Mkintroducable @x1)
      (= @u2 (Pulse.Class.Introducable.Mkintroducable_@0 @x1))
      (= @x3 (Pulse.Class.Introducable.Mkintroducable_@is @x1))
      (= @x4 (Pulse.Class.Introducable.Mkintroducable_@extra @x1))
      (= @x5 (Pulse.Class.Introducable.Mkintroducable_@concl @x1))
      (= @x6 (Pulse.Class.Introducable.Mkintroducable_@t @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Class.Introducable.introducable @u2 @x3 @x4 @x5 @x6)))
    :qid fuel_guarded_inversion_Pulse.Class.Introducable.introducable))
  :named fuel_guarded_inversion_Pulse.Class.Introducable.introducable))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.GhostSet.mem @u2 @x1 @x0 @x3))
      (Prims.b2t (FStar.GhostSet.mem @u2 @x1 @x0 @x4))))
    :pattern ((ApplyTT (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
  :named interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! (and
   ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
   (forall ((@u0 Universe))
    (! (IsTotFun (Pulse.Class.Introducable.introducable@tok @u0))
     :pattern ((Pulse.Class.Introducable.introducable@tok @u0))
     :qid kinding_Pulse.Class.Introducable.introducable@tok))
   ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (Pulse.Class.Introducable.introducable@tok @u0) @x1))
     :pattern ((ApplyTT (Pulse.Class.Introducable.introducable@tok @u0) @x1))
     :qid kinding_Pulse.Class.Introducable.introducable@tok.1))
   ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (Pulse.Class.Introducable.introducable@tok @u0) @x1) @x2))
     :pattern ((ApplyTT (ApplyTT (Pulse.Class.Introducable.introducable@tok @u0) @x1) @x2))
     :qid kinding_Pulse.Class.Introducable.introducable@tok.2))
   ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Class.Introducable.introducable@tok @u0) @x1) @x2) @x3))
     :pattern
      ((ApplyTT (ApplyTT (ApplyTT (Pulse.Class.Introducable.introducable@tok @u0) @x1) @x2) @x3))
     :qid kinding_Pulse.Class.Introducable.introducable@tok.3))
   ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_type @u0)))
      (HasType
       (Pulse.Class.Introducable.introducable @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
     :pattern ((Pulse.Class.Introducable.introducable @u0 @x1 @x2 @x3 @x4))
     :qid kinding_Pulse.Class.Introducable.introducable@tok.4)))
  :named kinding_Pulse.Class.Introducable.introducable@tok))
; kinding_Tm_arrow_77f5878d8d1dde128104bea1189c8927
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,65-24,59); use=Pulse.Class.Introducable.fst(24,14-24,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType
     (Tm_arrow_77f5878d8d1dde128104bea1189c8927 @x0 @x1 @x2 @x3 @u4)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_77f5878d8d1dde128104bea1189c8927 @x0 @x1 @x2 @x3 @u4)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u4))))
    :qid kinding_Tm_arrow_77f5878d8d1dde128104bea1189c8927))
  :named kinding_Tm_arrow_77f5878d8d1dde128104bea1189c8927))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(43,62-43,70); use=FStar.GhostSet.fsti(43,62-43,70)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(43,75-43,83); use=FStar.GhostSet.fsti(43,75-43,83)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid l_quant_interp_18fe556641080ba484831879e13990b0.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_18fe556641080ba484831879e13990b0))
  :named l_quant_interp_18fe556641080ba484831879e13990b0))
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
; Lemma: FStar.GhostSet.mem_subset
;;; Fact-ids: Name FStar.GhostSet.mem_subset; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(72,13-72,46); use=FStar.GhostSet.fsti(72,13-72,46)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          ;; def=FStar.GhostSet.fsti(72,24-72,32); use=FStar.GhostSet.fsti(72,24-72,32)
          (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
         ;; def=FStar.GhostSet.fsti(72,37-72,45); use=FStar.GhostSet.fsti(72,37-72,45)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.mem_subset.1)))
     ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fsti(73,12-73,26)
     (Valid
      ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fsti(73,12-73,26)
      (FStar.GhostSet.subset @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.mem_subset))
  :named lemma_FStar.GhostSet.mem_subset))
; Lemma: FStar.GhostSet.subset_mem
;;; Fact-ids: Name FStar.GhostSet.subset_mem; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(77,13-77,27); use=FStar.GhostSet.fsti(77,13-77,27)
      (Valid
       ;; def=FStar.GhostSet.fsti(77,13-77,27); use=FStar.GhostSet.fsti(77,13-77,27)
       (FStar.GhostSet.subset @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(78,12-78,45); use=FStar.GhostSet.fsti(78,12-78,45)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(78,23-78,31); use=FStar.GhostSet.fsti(78,23-78,31)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(78,36-78,44); use=FStar.GhostSet.fsti(78,36-78,44)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid lemma_FStar.GhostSet.subset_mem.1)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.subset_mem))
  :named lemma_FStar.GhostSet.subset_mem))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Class.Introducable.Mkintroducable_@0
      (Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Class.Introducable.Mkintroducable_@0))
  :named projection_inverse_Pulse.Class.Introducable.Mkintroducable_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Class.Introducable.Mkintroducable_@concl
      (Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Class.Introducable.Mkintroducable_@concl))
  :named projection_inverse_Pulse.Class.Introducable.Mkintroducable_@concl))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Class.Introducable.Mkintroducable_@extra
      (Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Class.Introducable.Mkintroducable_@extra))
  :named projection_inverse_Pulse.Class.Introducable.Mkintroducable_@extra))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Class.Introducable.Mkintroducable_@intro_aux
      (Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Class.Introducable.Mkintroducable_@intro_aux))
  :named projection_inverse_Pulse.Class.Introducable.Mkintroducable_@intro_aux))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Class.Introducable.Mkintroducable_@is
      (Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
     @x1)
    :pattern ((Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Class.Introducable.Mkintroducable_@is))
  :named projection_inverse_Pulse.Class.Introducable.Mkintroducable_@is))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Class.Introducable.Mkintroducable_@t
      (Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((Pulse.Class.Introducable.Mkintroducable @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Class.Introducable.Mkintroducable_@t))
  :named projection_inverse_Pulse.Class.Introducable.Mkintroducable_@t))
; subterm ordering
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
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
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.Introducable.Mkintroducable @u1 @x2 @x3 @x4 @x5 @x6)
      (Pulse.Class.Introducable.introducable @u1 @x7 @x8 @x9 @x10))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x6
       (Pulse.Class.Introducable.Mkintroducable @u1 @x2 @x3 @x4 @x5 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.Introducable.Mkintroducable @u1 @x2 @x3 @x4 @x5 @x6)
       (Pulse.Class.Introducable.introducable @u1 @x7 @x8 @x9 @x10)))
    :qid subterm_ordering_Pulse.Class.Introducable.Mkintroducable))
  :named subterm_ordering_Pulse.Class.Introducable.Mkintroducable))
; name-token correspondence
;;; Fact-ids: Name Pulse.Class.Introducable.introducable; Namespace Pulse.Class.Introducable; Name Pulse.Class.Introducable.Mkintroducable; Namespace Pulse.Class.Introducable
(assert
 (! ;; def=Pulse.Class.Introducable.fst(23,6-23,18); use=Pulse.Class.Introducable.fst(23,6-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Class.Introducable.introducable@tok @u0) @x1) @x2) @x3)
      @x4)
     (Pulse.Class.Introducable.introducable @u0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Class.Introducable.introducable@tok @u0) @x1) @x2) @x3)
       @x4))
    :pattern ((Pulse.Class.Introducable.introducable @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_Pulse.Class.Introducable.introducable@tok))
  :named token_correspondence_Pulse.Class.Introducable.introducable@tok))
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
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.subset @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.subset))
  :named typing_FStar.GhostSet.subset))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp_inames @u0) Pulse.Lib.Core.inames)
    :pattern ((Pulse.Lib.Core.emp_inames @u0))
    :qid typing_Pulse.Lib.Core.emp_inames))
  :named typing_Pulse.Lib.Core.emp_inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames_subset; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(187,4-187,17); use=Pulse.Lib.Core.fsti(187,4-187,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.inames))
     (HasType (Pulse.Lib.Core.inames_subset @x0 @x1) Prims.prop))
    :pattern ((Pulse.Lib.Core.inames_subset @x0 @x1))
    :qid typing_Pulse.Lib.Core.inames_subset))
  :named typing_Pulse.Lib.Core.inames_subset))
; typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
  :named typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; __: unit -> _: unit -> trade_f hyp concl
(declare-fun Tm_arrow_8cc46806593b60a8c421381e3f0da029 (Term Term Term Term) Term)
; kinding_Tm_arrow_8cc46806593b60a8c421381e3f0da029
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_8cc46806593b60a8c421381e3f0da029 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_8cc46806593b60a8c421381e3f0da029 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_8cc46806593b60a8c421381e3f0da029))
  :named kinding_Tm_arrow_8cc46806593b60a8c421381e3f0da029))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8cc46806593b60a8c421381e3f0da029 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8cc46806593b60a8c421381e3f0da029 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_8cc46806593b60a8c421381e3f0da029))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_8cc46806593b60a8c421381e3f0da029))
; interpretation_Tm_arrow_8cc46806593b60a8c421381e3f0da029
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8cc46806593b60a8c421381e3f0da029 @x1 @x2 @x3 @x4))
     (and
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_775378f3c81f5380b3dd8ab4b112d50e @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_8cc46806593b60a8c421381e3f0da029.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8cc46806593b60a8c421381e3f0da029 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_8cc46806593b60a8c421381e3f0da029))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_8cc46806593b60a8c421381e3f0da029))
; Encoding query formula : forall (t: Type)
;   (is: Pulse.Lib.Core.inames)
;   (is': Pulse.Lib.Core.inames)
;   (hyp: Pulse.Lib.Core.slprop)
;   (extra: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (_: Pulse.Class.Introducable.introducable is' (extra ** hyp) concl t)
;   (k: t)
;   (f_elim: (__: Prims.unit -> _: Prims.unit -> Pulse.Lib.Trade.trade_f hyp concl)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(50,2-52,3): st
; @Pulse.Lib.Trade.fst(50,2-52,3): Tm_ST
; @Pulse.Lib.Trade.fst(50,2-52,3): check_bind
; @Pulse.Lib.Trade.fst(50,2-52,3): Tm_Bind
; @Pulse.Lib.Trade.fst(50,2-52,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.introducable_trade_aux] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 Pulse.Lib.Core.slprop)
       (HasType
        @x6
        (Pulse.Class.Introducable.introducable a @x2 (Pulse.Lib.Core.op_Star_Star @x4 @x3) @x5 @x0))
       (HasType @x7 @x0)
       (HasType @x8 (Tm_arrow_8cc46806593b60a8c421381e3f0da029 @x2 @x3 @x4 @x5)))
      ;; def=Pulse.Lib.Trade.fst(34,3-34,14); use=Pulse.Lib.Trade.fst(50,2-50,13)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(34,3-34,14); use=Pulse.Lib.Trade.fst(50,2-50,13)
       (Valid
        ;; def=Pulse.Lib.Trade.fst(34,3-34,14); use=Pulse.Lib.Trade.fst(50,2-50,13)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x1))))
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

; QUERY ID: (Pulse.Lib.Trade.introducable_trade_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (_extra3: FStar.Ghost.erased Pulse.Lib.Core.slprop)
;   (__: Prims.squash (FStar.Nonempty.nonempty (Pulse.Lib.Trade.trade_elim_t is hyp _extra3 concl))).
;   FStar.Nonempty.nonempty (Pulse.Lib.Trade.trade_elim_t is hyp _extra3 concl)
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(74,10-74,66): check_return
; @Pulse.Lib.Trade.fst(74,10-74,66): Tm_Return
; @Pulse.Lib.Trade.fst(73,57-78,5): check_bind
; @Pulse.Lib.Trade.fst(73,57-78,5): check_tot_bind
; @Pulse.Lib.Trade.fst(73,57-78,5): Tm_TotBind
; @Pulse.Lib.Trade.fst(73,2-73,56): check_assert
; @Pulse.Lib.Trade.fst(73,2-73,56): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.fst(72,2-72,68): check_assert
; @Pulse.Lib.Trade.fst(72,2-72,68): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.fst(71,2-71,30): check_assert
; @Pulse.Lib.Trade.fst(71,2-71,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.fst(71,2-78,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.deconstruct_trade] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType
        @x3
        (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
       (HasType
        @x4
        (Prims.squash
         (FStar.Nonempty.nonempty
          (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
          (Pulse.Lib.Trade.trade_elim_t
           @x0
           @x1
           (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x3)
           @x2)))))
      ;; def=FStar.Nonempty.fsti(23,29-23,39); use=Pulse.Lib.Trade.fst(74,10-74,23)
      (or
       label_1
       ;; def=FStar.Nonempty.fsti(23,29-23,39); use=Pulse.Lib.Trade.fst(74,10-74,23)
       (Valid
        ;; def=FStar.Nonempty.fsti(23,29-23,39); use=Pulse.Lib.Trade.fst(74,10-74,23)
        (FStar.Nonempty.nonempty
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (Pulse.Lib.Trade.trade_elim_t
          @x0
          @x1
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x3)
          @x2)))))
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

; QUERY ID: (Pulse.Lib.Trade.deconstruct_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Nonempty.nonempty_elim (Universe Term) Term)
(declare-fun FStar.Pervasives.dfst (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun Prims.Mkdtuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@0 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@1 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@_1 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@_2 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@a (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@b (Term) Term)
(declare-fun Prims.__proj__Mkdtuple2__item___1 (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun Prims.dtuple2 (Universe Universe Term Term) Term)
; token
(declare-fun Prims.dtuple2@tok (Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
(declare-fun Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 (Universe) Term)
; Discriminator definition
(define-fun is-Prims.Mkdtuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 266)
  (=
   __@x0
   (Prims.Mkdtuple2
    (Prims.Mkdtuple2_@0 __@x0)
    (Prims.Mkdtuple2_@1 __@x0)
    (Prims.Mkdtuple2_@a __@x0)
    (Prims.Mkdtuple2_@b __@x0)
    (Prims.Mkdtuple2_@_1 __@x0)
    (Prims.Mkdtuple2_@_2 __@x0)))))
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
; Assumption: Prims.dtuple2__uu___haseq
;;; Fact-ids: Name Prims.dtuple2__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
        (forall ((@x4 Term) (@x5 Term))
         (! (implies
           (and (HasType @x4 @x2) (HasType @x5 (ApplyTT @x3 @x4)))
           (and (Valid (Prims.hasEq @u0 @x2)) (Valid (Prims.hasEq @u1 (ApplyTT @x3 @x4)))))
          :qid assumption_Prims.dtuple2__uu___haseq.2)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_Prims.dtuple2__uu___haseq.1))
    :qid assumption_Prims.dtuple2__uu___haseq))
  :named assumption_Prims.dtuple2__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 266 (Term_constr_id (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Prims.Mkdtuple2))
  :named constructor_distinct_Prims.Mkdtuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 257 (Term_constr_id (Prims.dtuple2 @u0 @u1 @x2 @x3)))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Prims.dtuple2))
  :named constructor_distinct_Prims.dtuple2))
; data constructor typing elim
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x7 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 (ApplyTT @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_Prims.Mkdtuple2))
  :named data_elim_Prims.Mkdtuple2))
; data constructor typing intro
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 (ApplyTT @x4 @x5)))
     (HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Prims.Mkdtuple2@tok))
  :named data_typing_intro_Prims.Mkdtuple2@tok))
; Equation for FStar.Pervasives.dfst
;;; Fact-ids: Name FStar.Pervasives.dfst; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(589,4-589,8); use=FStar.Pervasives.fsti(589,4-589,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4)
     (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.dfst))
  :named equation_FStar.Pervasives.dfst))
; fresh token
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 258 (Term_constr_id (Prims.dtuple2@tok @u0 @u1)))
    :pattern ((Prims.dtuple2@tok @u0 @u1))
    :qid fresh_token_Prims.dtuple2@tok))
  :named fresh_token_Prims.dtuple2@tok))
; inversion axiom
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5))
     (and
      (is-Prims.Mkdtuple2 @x1)
      (= @u2 (Prims.Mkdtuple2_@0 @x1))
      (= @u3 (Prims.Mkdtuple2_@1 @x1))
      (= @x4 (Prims.Mkdtuple2_@a @x1))
      (= @x5 (Prims.Mkdtuple2_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Prims.dtuple2))
  :named fuel_guarded_inversion_Prims.dtuple2))
; haseq for Tm_refine_c30d2f9420b3c7338e3f495ba85ace23
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_type @u0))))
    :pattern ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0))))
    :qid haseqTm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named haseqTm_refine_c30d2f9420b3c7338e3f495ba85ace23))
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Prims.dtuple2@tok @u0 @u1))
     :pattern ((Prims.dtuple2@tok @u0 @u1))
     :qid kinding_Prims.dtuple2@tok))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :qid kinding_Prims.dtuple2@tok.1))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
      (HasType (Prims.dtuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
     :qid kinding_Prims.dtuple2@tok.2)))
  :named kinding_Prims.dtuple2@tok))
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
; Projector equation
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___1; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,16-472,18); use=Prims.fst(472,16-472,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4) (Prims.Mkdtuple2_@_1 @x4))
    :pattern ((Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_Prims.Mkdtuple2_@_1))
  :named proj_equation_Prims.Mkdtuple2_@_1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@0 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@0))
  :named projection_inverse_Prims.Mkdtuple2_@0))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@1))
  :named projection_inverse_Prims.Mkdtuple2_@1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_1))
  :named projection_inverse_Prims.Mkdtuple2_@_1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_2 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_2))
  :named projection_inverse_Prims.Mkdtuple2_@_2))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@a (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@a))
  :named projection_inverse_Prims.Mkdtuple2_@a))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@b (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@b))
  :named projection_inverse_Prims.Mkdtuple2_@b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type @u2))
      ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.Nonempty.fsti(23,29-23,39)
      (Valid
       ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.Nonempty.fsti(23,29-23,39)
       (FStar.Nonempty.nonempty @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u2)))
    :qid refinement_interpretation_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named refinement_interpretation_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
; refinement kinding
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named refinement_kinding_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
; subterm ordering
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_Prims.Mkdtuple2))
  :named subterm_ordering_Prims.Mkdtuple2))
; name-token correspondence
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3) (Prims.dtuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_Prims.dtuple2@tok))
  :named token_correspondence_Prims.dtuple2@tok))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,4-23,17); use=FStar.Nonempty.fsti(23,4-23,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0))
     (HasType (FStar.Nonempty.nonempty_elim @u0 @x1) @x1))
    :pattern ((FStar.Nonempty.nonempty_elim @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty_elim))
  :named typing_FStar.Nonempty.nonempty_elim))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.dfst; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(589,4-589,8); use=FStar.Pervasives.fsti(589,4-589,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.dfst))
  :named typing_FStar.Pervasives.dfst))
; free var typing
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___1; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,16-472,18); use=Prims.fst(472,16-472,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Prims.__proj__Mkdtuple2__item___1))
  :named typing_Prims.__proj__Mkdtuple2__item___1))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8ecaaac3724ef1da601b0c44e3a23684 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(74,60-74,65); use=Pulse.Lib.Trade.fst(74,10-74,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_8ecaaac3724ef1da601b0c44e3a23684 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8ecaaac3724ef1da601b0c44e3a23684 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8ecaaac3724ef1da601b0c44e3a23684))
  :named refinement_kinding_Tm_refine_8ecaaac3724ef1da601b0c44e3a23684))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(74,60-74,65); use=Pulse.Lib.Trade.fst(74,10-74,65)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8ecaaac3724ef1da601b0c44e3a23684 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.fst(74,60-74,65); use=Pulse.Lib.Trade.fst(74,10-74,65)
      (=
       @x2
       (FStar.Nonempty.nonempty_elim
        (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (Pulse.Lib.Trade.trade_elim_t
         @x3
         @x4
         (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x5)
         @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_8ecaaac3724ef1da601b0c44e3a23684 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_8ecaaac3724ef1da601b0c44e3a23684))
  :named refinement_interpretation_Tm_refine_8ecaaac3724ef1da601b0c44e3a23684))
; haseq for Tm_refine_8ecaaac3724ef1da601b0c44e3a23684
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(74,60-74,65); use=Pulse.Lib.Trade.fst(74,10-74,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8ecaaac3724ef1da601b0c44e3a23684 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_8ecaaac3724ef1da601b0c44e3a23684 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_8ecaaac3724ef1da601b0c44e3a23684))
  :named haseqTm_refine_8ecaaac3724ef1da601b0c44e3a23684))
; p: erased slprop -> Prims.GTot Type
(declare-fun Tm_arrow_9124e6c9832268971f3e5ea4c28add7b () Term)
; kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
  :named kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(76,44-76,57); use=Pulse.Lib.Trade.fst(76,41-76,97)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(76,44-76,57); use=Pulse.Lib.Trade.fst(76,41-76,97)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (and
      ;; def=Pulse.Lib.Trade.fst(76,44-76,57); use=Pulse.Lib.Trade.fst(76,41-76,97)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
(declare-fun Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 (Term Term Term) Term)
; typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(76,60-76,72); use=Pulse.Lib.Trade.fst(76,60-76,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
     Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
    :pattern ((Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))
    :qid typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(76,60-76,72); use=Pulse.Lib.Trade.fst(76,60-76,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Trade.trade_elim_t
      @x1
      @x2
      (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0)
      @x3))
    :pattern ((ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))


(declare-fun Tm_refine_b61f2b6d4df38f089ba5ac6af632e027 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(76,33-76,34); use=Pulse.Lib.Trade.fst(76,33-76,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_b61f2b6d4df38f089ba5ac6af632e027 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b61f2b6d4df38f089ba5ac6af632e027 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b61f2b6d4df38f089ba5ac6af632e027))
  :named refinement_kinding_Tm_refine_b61f2b6d4df38f089ba5ac6af632e027))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(76,33-76,34); use=Pulse.Lib.Trade.fst(76,33-76,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b61f2b6d4df38f089ba5ac6af632e027 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.fst(76,33-76,34); use=Pulse.Lib.Trade.fst(76,33-76,34)
      (=
       @x2
       (Prims.Mkdtuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
        (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x3 @x4 @x5)
        @x6
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b61f2b6d4df38f089ba5ac6af632e027 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_b61f2b6d4df38f089ba5ac6af632e027))
  :named refinement_interpretation_Tm_refine_b61f2b6d4df38f089ba5ac6af632e027))
; haseq for Tm_refine_b61f2b6d4df38f089ba5ac6af632e027
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(76,33-76,34); use=Pulse.Lib.Trade.fst(76,33-76,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_b61f2b6d4df38f089ba5ac6af632e027 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_b61f2b6d4df38f089ba5ac6af632e027 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_b61f2b6d4df38f089ba5ac6af632e027))
  :named haseqTm_refine_b61f2b6d4df38f089ba5ac6af632e027))


; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (_extra3: FStar.Ghost.erased Pulse.Lib.Core.slprop)
;   (__: Prims.squash (FStar.Nonempty.nonempty (Pulse.Lib.Trade.trade_elim_t is hyp _extra3 concl)))
;   (f: Pulse.Lib.Trade.trade_elim_t is hyp _extra3 concl)
;   (__:
;   Prims.squash (f ==
;       FStar.Nonempty.nonempty_elim (Pulse.Lib.Trade.trade_elim_t is hyp _extra3 concl)))
;   (res: p: FStar.Ghost.erased Pulse.Lib.Core.slprop & Pulse.Lib.Trade.trade_elim_t is hyp p concl)
;   (__: Prims.squash (res == (| _extra3, f |))).
;   _extra3 == FStar.Pervasives.dfst res
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.deconstruct_trade] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType
        @x3
        (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
       (HasType
        @x4
        (Prims.squash
         (FStar.Nonempty.nonempty
          (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
          (Pulse.Lib.Trade.trade_elim_t
           @x0
           @x1
           (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x3)
           @x2))))
       (HasType
        @x5
        (Pulse.Lib.Trade.trade_elim_t
         @x0
         @x1
         (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x3)
         @x2))
       (HasType @x6 (Tm_refine_8ecaaac3724ef1da601b0c44e3a23684 @x5 @x0 @x1 @x3 @x2))
       (HasType
        @x7
        (Prims.dtuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
         (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)))
       (HasType @x8 (Tm_refine_b61f2b6d4df38f089ba5ac6af632e027 @x7 @x0 @x1 @x2 @x3 @x5)))
      ;; def=Pulse.Lib.Trade.fst(77,10-77,47); use=Pulse.Lib.Trade.fst(77,10-77,47)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(77,10-77,47); use=Pulse.Lib.Trade.fst(77,10-77,47)
       (=
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x3)
        (FStar.Ghost.reveal
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         Pulse.Lib.Core.slprop
         (FStar.Pervasives.dfst
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
          (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
          @x7)))))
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

; QUERY ID: (Pulse.Lib.Trade.deconstruct_trade, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.dsnd (Universe Universe Term Term Term) Term)
(declare-fun Prims.__proj__Mkdtuple2__item___2 (Universe Universe Term Term Term) Term)
; Equation for FStar.Pervasives.dsnd
;;; Fact-ids: Name FStar.Pervasives.dsnd; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(593,4-593,8); use=FStar.Pervasives.fsti(593,4-593,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4)
     (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.dsnd))
  :named equation_FStar.Pervasives.dsnd))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,25-472,27); use=Prims.fst(472,25-472,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4) (Prims.Mkdtuple2_@_2 @x4))
    :pattern ((Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_Prims.Mkdtuple2_@_2))
  :named proj_equation_Prims.Mkdtuple2_@_2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.dsnd; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(593,4-593,8); use=FStar.Pervasives.fsti(593,4-593,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4)
      (ApplyTT @x3 (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))))
    :pattern ((FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.dsnd))
  :named typing_FStar.Pervasives.dsnd))
; free var typing
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,25-472,27); use=Prims.fst(472,25-472,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType
      (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4)
      (ApplyTT @x3 (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))))
    :pattern ((Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Prims.__proj__Mkdtuple2__item___2))
  :named typing_Prims.__proj__Mkdtuple2__item___2))
(push) ;; push{1
(declare-fun label_1 () Bool)
; extra: erased slprop -> Prims.GTot Type
(declare-fun Tm_arrow_9124e6c9832268971f3e5ea4c28add7b () Term)
; kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
  :named kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (and
      ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
(declare-fun Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 (Term Term Term) Term)
; typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
     Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
    :pattern ((Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))
    :qid typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Trade.trade_elim_t
      @x1
      @x2
      (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0)
      @x3))
    :pattern ((ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))




(declare-fun Tm_refine_0475227d578706c7b555679d7cf03d34 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-93,18); use=Pulse.Lib.Trade.fst(68,21-93,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0475227d578706c7b555679d7cf03d34))
  :named refinement_kinding_Tm_refine_0475227d578706c7b555679d7cf03d34))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-93,18); use=Pulse.Lib.Trade.fst(68,21-93,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.fst(68,28-93,18); use=Pulse.Lib.Trade.fst(68,21-93,18)
      (=
       @x2
       (FStar.Pervasives.dsnd
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
        (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x3 @x4 @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0475227d578706c7b555679d7cf03d34))
  :named refinement_interpretation_Tm_refine_0475227d578706c7b555679d7cf03d34))
; haseq for Tm_refine_0475227d578706c7b555679d7cf03d34
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-93,18); use=Pulse.Lib.Trade.fst(68,21-93,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0475227d578706c7b555679d7cf03d34))
  :named haseqTm_refine_0475227d578706c7b555679d7cf03d34))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (res:
;   extra: FStar.Ghost.erased Pulse.Lib.Core.slprop & Pulse.Lib.Trade.trade_elim_t is hyp extra concl)
;   (f: Pulse.Lib.Trade.trade_elim_t is hyp res._1 concl)
;   (__: Prims.squash (f == FStar.Pervasives.dsnd res)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(94,2-94,28): Tm_Rewrite
; @Pulse.Lib.Trade.fst(94,2-94,28): check_bind
; @Pulse.Lib.Trade.fst(94,2-94,28): Tm_Bind
; @Pulse.Lib.Trade.fst(94,2-94,28): check_assert
; @Pulse.Lib.Trade.fst(94,2-94,28): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.fst(92,43-95,11): check_bind
; @Pulse.Lib.Trade.fst(92,43-95,11): check_tot_bind
; @Pulse.Lib.Trade.fst(92,43-95,11): Tm_TotBind
; @Pulse.Lib.Trade.fst(91,1-95,11): check_bind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_Bind
; @Pulse.Lib.Trade.fst(91,1-95,11): check_tot_bind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_TotBind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.elim_trade] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType
        @x3
        (Prims.dtuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
         (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)))
       (HasType
        @x4
        (Pulse.Lib.Trade.trade_elim_t
         @x0
         @x1
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          Pulse.Lib.Core.slprop
          (Prims.__proj__Mkdtuple2__item___1
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
           (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
           (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
           @x3))
         @x2))
       (HasType @x5 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x4 @x0 @x1 @x2 @x3)))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x0))))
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

; QUERY ID: (Pulse.Lib.Trade.elim_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; extra: erased slprop -> Prims.GTot Type
(declare-fun Tm_arrow_9124e6c9832268971f3e5ea4c28add7b () Term)
; kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
  :named kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (and
      ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
(declare-fun Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 (Term Term Term) Term)
; typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
     Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
    :pattern ((Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))
    :qid typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Trade.trade_elim_t
      @x1
      @x2
      (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0)
      @x3))
    :pattern ((ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))


; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (res:
;   extra: FStar.Ghost.erased Pulse.Lib.Core.slprop & Pulse.Lib.Trade.trade_elim_t is hyp extra concl)
;   (f: Pulse.Lib.Trade.trade_elim_t is hyp res._1 concl).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.Trade.fst(92,43-95,11): check_bind
; @Pulse.Lib.Trade.fst(92,43-95,11): check_tot_bind
; @Pulse.Lib.Trade.fst(92,43-95,11): Tm_TotBind
; @Pulse.Lib.Trade.fst(91,1-95,11): check_bind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_Bind
; @Pulse.Lib.Trade.fst(91,1-95,11): check_tot_bind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_TotBind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.elim_trade] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType
        @x3
        (Prims.dtuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
         (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)))
       (HasType
        @x4
        (Pulse.Lib.Trade.trade_elim_t
         @x0
         @x1
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          Pulse.Lib.Core.slprop
          (Prims.__proj__Mkdtuple2__item___1
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
           (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
           (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
           @x3))
         @x2)))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x0))))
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

; QUERY ID: (Pulse.Lib.Trade.elim_trade, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; extra: erased slprop -> Prims.GTot Type
(declare-fun Tm_arrow_9124e6c9832268971f3e5ea4c28add7b () Term)
; kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
  :named kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (and
      ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(92,12-92,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
(declare-fun Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 (Term Term Term) Term)
; typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
     Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
    :pattern ((Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))
    :qid typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(92,12-92,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Trade.trade_elim_t
      @x1
      @x2
      (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0)
      @x3))
    :pattern ((ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (res:
;   extra: FStar.Ghost.erased Pulse.Lib.Core.slprop & Pulse.Lib.Trade.trade_elim_t is hyp extra concl)
; .
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(93,10-93,18): check_return
; @Pulse.Lib.Trade.fst(93,10-93,18): Tm_Return
; @Pulse.Lib.Trade.fst(92,43-95,11): check_bind
; @Pulse.Lib.Trade.fst(92,43-95,11): check_tot_bind
; @Pulse.Lib.Trade.fst(92,43-95,11): Tm_TotBind
; @Pulse.Lib.Trade.fst(91,1-95,11): check_bind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_Bind
; @Pulse.Lib.Trade.fst(91,1-95,11): check_tot_bind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_TotBind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.elim_trade] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType
        @x3
        (Prims.dtuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
         (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x0))))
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

; QUERY ID: (Pulse.Lib.Trade.elim_trade, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (is: Pulse.Lib.Core.inames) (hyp: Pulse.Lib.Core.slprop) (concl: Pulse.Lib.Core.slprop).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(92,12-92,42): st
; @Pulse.Lib.Trade.fst(92,12-92,42): Tm_ST
; @Pulse.Lib.Trade.fst(91,1-95,11): check_bind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_Bind
; @Pulse.Lib.Trade.fst(91,1-95,11): check_tot_bind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_TotBind
; @Pulse.Lib.Trade.fst(91,1-95,11): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.elim_trade] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop))
      ;; def=Pulse.Lib.Trade.fst(92,12-92,29); use=Pulse.Lib.Trade.fst(92,12-92,29)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(92,12-92,29); use=Pulse.Lib.Trade.fst(92,12-92,29)
       (Valid
        ;; def=Pulse.Lib.Trade.fst(92,12-92,29); use=Pulse.Lib.Trade.fst(92,12-92,29)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x0))))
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

; QUERY ID: (Pulse.Lib.Trade.elim_trade, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a746c77e626a0078da8f811853aa7dc3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named refinement_kinding_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.inames)
      ;; def=Pulse.Lib.Trade.fst(101,17-101,30); use=Pulse.Lib.Trade.fst(101,17-101,30)
      (Valid
       ;; def=Pulse.Lib.Trade.fst(101,17-101,30); use=Pulse.Lib.Trade.fst(101,17-101,30)
       (Pulse.Lib.Core.inames_subset @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x2)))
    :qid refinement_interpretation_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named refinement_interpretation_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
; haseq for Tm_refine_a746c77e626a0078da8f811853aa7dc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Core.inames)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0))))
    :qid haseqTm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named haseqTm_refine_a746c77e626a0078da8f811853aa7dc3))
; extra: erased slprop -> Prims.GTot Type
(declare-fun Tm_arrow_9124e6c9832268971f3e5ea4c28add7b () Term)
; kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
  :named kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (and
      ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
(declare-fun Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 (Term Term Term) Term)
; typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
     Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
    :pattern ((Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))
    :qid typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Trade.trade_elim_t
      @x1
      @x2
      (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0)
      @x3))
    :pattern ((ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))




(declare-fun Tm_refine_0475227d578706c7b555679d7cf03d34 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-109,20); use=Pulse.Lib.Trade.fst(68,21-109,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0475227d578706c7b555679d7cf03d34))
  :named refinement_kinding_Tm_refine_0475227d578706c7b555679d7cf03d34))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-109,20); use=Pulse.Lib.Trade.fst(68,21-109,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.fst(68,28-109,20); use=Pulse.Lib.Trade.fst(68,21-109,20)
      (=
       @x2
       (FStar.Pervasives.dsnd
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
        (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x3 @x4 @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0475227d578706c7b555679d7cf03d34))
  :named refinement_interpretation_Tm_refine_0475227d578706c7b555679d7cf03d34))
; haseq for Tm_refine_0475227d578706c7b555679d7cf03d34
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-109,20); use=Pulse.Lib.Trade.fst(68,21-109,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0475227d578706c7b555679d7cf03d34))
  :named haseqTm_refine_0475227d578706c7b555679d7cf03d34))
; Encoding query formula : forall (is1: Pulse.Lib.Core.inames)
;   (is2: Pulse.Lib.Core.inames{Pulse.Lib.Core.inames_subset is1 is2}) (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (res:
;   extra: FStar.Ghost.erased Pulse.Lib.Core.slprop & Pulse.Lib.Trade.trade_elim_t is1 hyp extra concl)
;   (__: Prims.unit) (_: Prims.unit) (f: Pulse.Lib.Trade.trade_elim_t is1 hyp res._1 concl)
;   (__: Prims.squash (f == FStar.Pervasives.dsnd res)) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset is1 is2
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(111,4-111,13): st
; @Pulse.Lib.Trade.fst(111,4-111,13): Tm_ST
; @Pulse.Lib.Trade.fst(111,4-111,13): Tm_Return
; @Pulse.Lib.Trade.fst(110,4-110,30): check_bind
; @Pulse.Lib.Trade.fst(110,4-110,30): Tm_Bind
; @Pulse.Lib.Trade.fst(110,4-110,30): check_assert
; @Pulse.Lib.Trade.fst(110,4-110,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.fst(108,49-111,13): check_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): check_tot_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): Tm_TotBind
; @Pulse.Lib.Trade.fst(108,49-111,13): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(108,2-112,3): check_bind
; @Pulse.Lib.Trade.fst(108,2-112,3): Tm_Bind
; @Pulse.Lib.Trade.fst(105,1-112,4): check_bind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_Bind
; @Pulse.Lib.Trade.fst(105,1-112,4): check_tot_bind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_TotBind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.trade_sub_inv] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0))
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType
        @x4
        (Prims.dtuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
         (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x2 @x3)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (Pulse.Lib.Trade.trade_elim_t
         @x0
         @x2
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          Pulse.Lib.Core.slprop
          (Prims.__proj__Mkdtuple2__item___1
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
           (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
           (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x2 @x3)
           @x4))
         @x3))
       (HasType @x8 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x7 @x0 @x2 @x3 @x4))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.Trade.fst(106,30-106,33); use=Pulse.Lib.Trade.fst(106,30-106,33)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(106,30-106,33); use=Pulse.Lib.Trade.fst(106,30-106,33)
       (Valid
        ;; def=Pulse.Lib.Trade.fst(106,30-106,33); use=Pulse.Lib.Trade.fst(106,30-106,33)
        (Pulse.Lib.Core.inames_subset @x0 @x1))))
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

; QUERY ID: (Pulse.Lib.Trade.trade_sub_inv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a746c77e626a0078da8f811853aa7dc3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named refinement_kinding_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.inames)
      ;; def=Pulse.Lib.Trade.fst(101,17-101,30); use=Pulse.Lib.Trade.fst(101,17-101,30)
      (Valid
       ;; def=Pulse.Lib.Trade.fst(101,17-101,30); use=Pulse.Lib.Trade.fst(101,17-101,30)
       (Pulse.Lib.Core.inames_subset @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x2)))
    :qid refinement_interpretation_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named refinement_interpretation_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
; haseq for Tm_refine_a746c77e626a0078da8f811853aa7dc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Core.inames)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0))))
    :qid haseqTm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named haseqTm_refine_a746c77e626a0078da8f811853aa7dc3))
; extra: erased slprop -> Prims.GTot Type
(declare-fun Tm_arrow_9124e6c9832268971f3e5ea4c28add7b () Term)
; kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
  :named kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (and
      ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
(declare-fun Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 (Term Term Term) Term)
; typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
     Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
    :pattern ((Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))
    :qid typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Trade.trade_elim_t
      @x1
      @x2
      (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0)
      @x3))
    :pattern ((ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))




(declare-fun Tm_refine_0475227d578706c7b555679d7cf03d34 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-109,20); use=Pulse.Lib.Trade.fst(68,21-109,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0475227d578706c7b555679d7cf03d34))
  :named refinement_kinding_Tm_refine_0475227d578706c7b555679d7cf03d34))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-109,20); use=Pulse.Lib.Trade.fst(68,21-109,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.fst(68,28-109,20); use=Pulse.Lib.Trade.fst(68,21-109,20)
      (=
       @x2
       (FStar.Pervasives.dsnd
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
        (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x3 @x4 @x5)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0475227d578706c7b555679d7cf03d34))
  :named refinement_interpretation_Tm_refine_0475227d578706c7b555679d7cf03d34))
; haseq for Tm_refine_0475227d578706c7b555679d7cf03d34
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,28-109,20); use=Pulse.Lib.Trade.fst(68,21-109,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0475227d578706c7b555679d7cf03d34 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0475227d578706c7b555679d7cf03d34))
  :named haseqTm_refine_0475227d578706c7b555679d7cf03d34))
; Encoding query formula : forall (is1: Pulse.Lib.Core.inames)
;   (is2: Pulse.Lib.Core.inames{Pulse.Lib.Core.inames_subset is1 is2})
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (res:
;   extra: FStar.Ghost.erased Pulse.Lib.Core.slprop & Pulse.Lib.Trade.trade_elim_t is1 hyp extra concl)
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (f: Pulse.Lib.Trade.trade_elim_t is1 hyp res._1 concl)
;   (__: Prims.squash (f == FStar.Pervasives.dsnd res)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is2
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(110,4-110,30): Tm_Rewrite
; @Pulse.Lib.Trade.fst(110,4-110,30): check_bind
; @Pulse.Lib.Trade.fst(110,4-110,30): Tm_Bind
; @Pulse.Lib.Trade.fst(110,4-110,30): check_assert
; @Pulse.Lib.Trade.fst(110,4-110,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.fst(108,49-111,13): check_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): check_tot_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): Tm_TotBind
; @Pulse.Lib.Trade.fst(108,49-111,13): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(108,2-112,3): check_bind
; @Pulse.Lib.Trade.fst(108,2-112,3): Tm_Bind
; @Pulse.Lib.Trade.fst(105,1-112,4): check_bind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_Bind
; @Pulse.Lib.Trade.fst(105,1-112,4): check_tot_bind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_TotBind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.trade_sub_inv] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0))
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType
        @x4
        (Prims.dtuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
         (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x2 @x3)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (Pulse.Lib.Trade.trade_elim_t
         @x0
         @x2
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          Pulse.Lib.Core.slprop
          (Prims.__proj__Mkdtuple2__item___1
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
           (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
           (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x2 @x3)
           @x4))
         @x3))
       (HasType @x8 (Tm_refine_0475227d578706c7b555679d7cf03d34 @x7 @x0 @x2 @x3 @x4)))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x1))))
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

; QUERY ID: (Pulse.Lib.Trade.trade_sub_inv, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a746c77e626a0078da8f811853aa7dc3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named refinement_kinding_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.inames)
      ;; def=Pulse.Lib.Trade.fst(101,17-101,30); use=Pulse.Lib.Trade.fst(101,17-101,30)
      (Valid
       ;; def=Pulse.Lib.Trade.fst(101,17-101,30); use=Pulse.Lib.Trade.fst(101,17-101,30)
       (Pulse.Lib.Core.inames_subset @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x2)))
    :qid refinement_interpretation_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named refinement_interpretation_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
; haseq for Tm_refine_a746c77e626a0078da8f811853aa7dc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Core.inames)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0))))
    :qid haseqTm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named haseqTm_refine_a746c77e626a0078da8f811853aa7dc3))
; extra: erased slprop -> Prims.GTot Type
(declare-fun Tm_arrow_9124e6c9832268971f3e5ea4c28add7b () Term)
; kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
  :named kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (and
      ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
(declare-fun Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 (Term Term Term) Term)
; typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
     Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
    :pattern ((Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))
    :qid typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Trade.trade_elim_t
      @x1
      @x2
      (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0)
      @x3))
    :pattern ((ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))


; Encoding query formula : forall (is1: Pulse.Lib.Core.inames)
;   (is2: Pulse.Lib.Core.inames{Pulse.Lib.Core.inames_subset is1 is2})
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (res:
;   extra: FStar.Ghost.erased Pulse.Lib.Core.slprop & Pulse.Lib.Trade.trade_elim_t is1 hyp extra concl)
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (f: Pulse.Lib.Trade.trade_elim_t is1 hyp res._1 concl).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is2
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): check_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): check_tot_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): Tm_TotBind
; @Pulse.Lib.Trade.fst(108,49-111,13): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(108,2-112,3): check_bind
; @Pulse.Lib.Trade.fst(108,2-112,3): Tm_Bind
; @Pulse.Lib.Trade.fst(105,1-112,4): check_bind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_Bind
; @Pulse.Lib.Trade.fst(105,1-112,4): check_tot_bind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_TotBind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.trade_sub_inv] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0))
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType
        @x4
        (Prims.dtuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
         (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x2 @x3)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (Pulse.Lib.Trade.trade_elim_t
         @x0
         @x2
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          Pulse.Lib.Core.slprop
          (Prims.__proj__Mkdtuple2__item___1
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
           (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
           (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x2 @x3)
           @x4))
         @x3)))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x1))))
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

; QUERY ID: (Pulse.Lib.Trade.trade_sub_inv, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a746c77e626a0078da8f811853aa7dc3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named refinement_kinding_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.inames)
      ;; def=Pulse.Lib.Trade.fst(101,17-101,30); use=Pulse.Lib.Trade.fst(101,17-101,30)
      (Valid
       ;; def=Pulse.Lib.Trade.fst(101,17-101,30); use=Pulse.Lib.Trade.fst(101,17-101,30)
       (Pulse.Lib.Core.inames_subset @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x2)))
    :qid refinement_interpretation_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named refinement_interpretation_Tm_refine_a746c77e626a0078da8f811853aa7dc3))
; haseq for Tm_refine_a746c77e626a0078da8f811853aa7dc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(101,2-101,41); use=Pulse.Lib.Trade.fst(101,2-101,41)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Core.inames)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0))))
    :qid haseqTm_refine_a746c77e626a0078da8f811853aa7dc3))
  :named haseqTm_refine_a746c77e626a0078da8f811853aa7dc3))
; extra: erased slprop -> Prims.GTot Type
(declare-fun Tm_arrow_9124e6c9832268971f3e5ea4c28add7b () Term)
; kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
  :named kinding_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
; interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
     (and
      ;; def=Pulse.Lib.Trade.fst(68,21-68,34); use=Pulse.Lib.Trade.fst(106,12-106,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_9124e6c9832268971f3e5ea4c28add7b))
(declare-fun Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 (Term Term Term) Term)
; typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2)
     Tm_arrow_9124e6c9832268971f3e5ea4c28add7b)
    :pattern ((Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x1 @x2))
    :qid typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named typing_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(68,37-68,49); use=Pulse.Lib.Trade.fst(106,12-106,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Trade.trade_elim_t
      @x1
      @x2
      (FStar.Ghost.reveal (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop @x0)
      @x3))
    :pattern ((ApplyTT (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
  :named interpretation_Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92))
; Encoding query formula : forall (is1: Pulse.Lib.Core.inames)
;   (is2: Pulse.Lib.Core.inames{Pulse.Lib.Core.inames_subset is1 is2})
;   (hyp: Pulse.Lib.Core.slprop)
;   (concl: Pulse.Lib.Core.slprop)
;   (res:
;   extra: FStar.Ghost.erased Pulse.Lib.Core.slprop & Pulse.Lib.Trade.trade_elim_t is1 hyp extra concl)
;   (__: Prims.unit)
;   (_: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is2
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(109,12-109,20): check_return
; @Pulse.Lib.Trade.fst(109,12-109,20): Tm_Return
; @Pulse.Lib.Trade.fst(108,49-111,13): check_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): check_tot_bind
; @Pulse.Lib.Trade.fst(108,49-111,13): Tm_TotBind
; @Pulse.Lib.Trade.fst(108,49-111,13): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(108,2-112,3): check_bind
; @Pulse.Lib.Trade.fst(108,2-112,3): Tm_Bind
; @Pulse.Lib.Trade.fst(105,1-112,4): check_bind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_Bind
; @Pulse.Lib.Trade.fst(105,1-112,4): check_tot_bind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_TotBind
; @Pulse.Lib.Trade.fst(105,1-112,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.trade_sub_inv] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 (Tm_refine_a746c77e626a0078da8f811853aa7dc3 @x0))
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType
        @x4
        (Prims.dtuple2
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (FStar.Ghost.erased (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)
         (Tm_abs_f9ab1f1a8eae97a6a46339c1940c5a92 @x0 @x2 @x3)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x1))))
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

; QUERY ID: (Pulse.Lib.Trade.trade_sub_inv, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires q        ensures r
(declare-fun Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca (Term Term) Term)
; kinding_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(120,7-120,24); use=Pulse.Lib.Trade.fst(120,7-120,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca))
  :named kinding_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(120,7-120,24); use=Pulse.Lib.Trade.fst(120,7-120,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca @x2 @x3)))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca))
; interpretation_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.fst(120,7-120,24); use=Pulse.Lib.Trade.fst(120,7-120,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca @x1 @x2))
     (and
      ;; def=Pulse.Lib.Trade.fst(120,7-120,24); use=Pulse.Lib.Trade.fst(120,7-120,24)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           @x1
           (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca @x1 @x2)))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.Core.slprop)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires q
;            ensures r))
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(127,4-127,8): st
; @Pulse.Lib.Trade.fst(127,4-127,8): Tm_ST
; @Pulse.Lib.Trade.fst(127,4-127,8): Tm_Return
; @Pulse.Lib.Trade.fst(126,4-127,9): check_bind
; @Pulse.Lib.Trade.fst(126,4-127,9): Tm_Bind
; @Pulse.Lib.Trade.fst(126,4-127,9): check_bind
; @Pulse.Lib.Trade.fst(126,4-127,9): Tm_Bind
; @Pulse.Lib.Trade.fst(126,4-127,9): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(124,2-128,3): check_bind
; @Pulse.Lib.Trade.fst(124,2-128,3): Tm_Bind
; @Pulse.Lib.Trade.fst(124,2-128,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.trade_map] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_b9c4fa3c6628a00c3f8f9e001f4190ca @x2 @x3))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit))
      ;; def=Pulse.Lib.Trade.fst(120,30-120,40); use=Pulse.Lib.Trade.fst(127,4-127,5)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(120,30-120,40); use=Pulse.Lib.Trade.fst(127,4-127,5)
       (Valid
        ;; def=Pulse.Lib.Trade.fst(120,30-120,40); use=Pulse.Lib.Trade.fst(127,4-127,5)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x0))))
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

; QUERY ID: (Pulse.Lib.Trade.trade_map, 1)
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

; Encoding query formula : forall (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (p1 == p2))
;   (__: Prims.unit)
;   (_: Prims.unit).
;   p2 == p1
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.eq_as_trade] (...)’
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
       (HasType @x2 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit))
      ;; def=Pulse.Lib.Trade.fst(153,35-153,43); use=Pulse.Lib.Trade.fst(153,35-153,43)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(153,35-153,43); use=Pulse.Lib.Trade.fst(153,35-153,43)
       (= @x1 @x0)))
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

; QUERY ID: (Pulse.Lib.Trade.eq_as_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (__: Prims.squash (p1 == p2)).
;   p1 == p2
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(164,2-164,19): st
; @Pulse.Lib.Trade.fst(164,2-164,19): Tm_ST
; @Pulse.Lib.Trade.fst(164,2-166,5): check_bind
; @Pulse.Lib.Trade.fst(164,2-166,5): Tm_Bind
; @Pulse.Lib.Trade.fst(164,2-166,5): check_bind
; @Pulse.Lib.Trade.fst(164,2-166,5): Tm_Bind
; @Pulse.Lib.Trade.fst(164,2-166,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.rewrite_with_trade] (...)’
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
      ;; def=Pulse.Lib.Trade.fst(149,11-164,19); use=Pulse.Lib.Trade.fst(150,20-164,19)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(149,11-164,19); use=Pulse.Lib.Trade.fst(150,20-164,19)
       (= @x0 @x1)))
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

; QUERY ID: (Pulse.Lib.Trade.rewrite_with_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (p1 == p2))
;   (__: Prims.unit).
;   p1 == p2
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.rewrite_with_trade] (...)’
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
       (HasType @x2 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))
       (HasType @x3 Prims.unit))
      ;; def=Pulse.Lib.Trade.fst(165,10-165,18); use=Pulse.Lib.Trade.fst(165,10-165,18)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.fst(165,10-165,18); use=Pulse.Lib.Trade.fst(165,10-165,18)
       (= @x0 @x1)))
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

; QUERY ID: (Pulse.Lib.Trade.rewrite_with_trade, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun Pulse.Lib.Send.is_send_across (Term Term Term) Term)
(declare-fun Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 (Term Term) Term)
; _: Pulse.Lib.Loc.loc_id -> b
(declare-fun Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e (Term) Term)
; l: Pulse.Lib.Loc.loc_id -> l': Pulse.Lib.Loc.loc_id{g l == g l'}   -> ghost fn        requires Pulse.Lib.Core.on l p        ensures Pulse.Lib.Core.on l' p
(declare-fun Tm_arrow_98df6b662e2a6f23d0631625934df29a (Term Term) Term)
(declare-fun Tm_refine_f8054487d11620960cfe08a12ee2a7a5 (Term Term) Term)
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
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
; interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(565,43-565,52); use=Pulse.Lib.Core.fsti(565,43-565,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x1 @x2) @x0) (Pulse.Lib.Core.on @x1 @x2))
    :pattern ((ApplyTT (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
  :named interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
; kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
  :named kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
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
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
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
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (i1: Pulse.Lib.Send.is_send_across g p1)
;   (i2: Pulse.Lib.Send.is_send_across g p2) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{g l1 == g l'}) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_: Prims.unit) (__: Prims.unit).
;   g l2 == g l1
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(176,6-176,8): core_check_term_at_type
; @Pulse.Lib.Trade.fst(176,6-176,14): st
; @Pulse.Lib.Trade.fst(176,6-176,14): Tm_ST
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(174,4-185,5): check_bind
; @Pulse.Lib.Trade.fst(174,4-185,5): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): check_bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(173,2-187,3): check_bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_Bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.is_send_across_trade] (...)’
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
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4))
       (HasType @x7 Pulse.Lib.Loc.loc_id)
       (HasType @x8 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit))
      ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
       (= (ApplyTT @x1 @x8) (ApplyTT @x1 @x7))))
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

; QUERY ID: (Pulse.Lib.Trade.is_send_across_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (i1: Pulse.Lib.Send.is_send_across g p1)
;   (i2: Pulse.Lib.Send.is_send_across g p2) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{g l1 == g l'}) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_: Prims.unit) (__: Prims.unit) (__: Prims.unit) (__: Prims.unit) (_: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(181,8-181,19): st
; @Pulse.Lib.Trade.fst(181,8-181,19): Tm_ST
; @Pulse.Lib.Trade.fst(181,8-181,19): Tm_Return
; @Pulse.Lib.Trade.fst(180,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(180,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(180,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(180,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(179,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(179,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(179,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(179,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(178,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(178,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(177,6-182,7): check_bind
; @Pulse.Lib.Trade.fst(177,6-182,7): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(177,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(174,4-185,5): check_bind
; @Pulse.Lib.Trade.fst(174,4-185,5): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): check_bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(173,2-187,3): check_bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_Bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.is_send_across_trade] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4))
       (HasType @x7 Pulse.Lib.Loc.loc_id)
       (HasType @x8 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit)
       (HasType @x16 Prims.unit)
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit))
      ;; def=Pulse.Lib.Core.fsti(531,35-531,45); use=Pulse.Lib.Trade.fst(181,8-181,16)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(531,35-531,45); use=Pulse.Lib.Trade.fst(181,8-181,16)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(531,35-531,45); use=Pulse.Lib.Trade.fst(181,8-181,16)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x2))))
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

; QUERY ID: (Pulse.Lib.Trade.is_send_across_trade, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (i1: Pulse.Lib.Send.is_send_across g p1)
;   (i2: Pulse.Lib.Send.is_send_across g p2) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{g l1 == g l'}) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_: Prims.unit) (__: Prims.unit) (__: Prims.unit) (__: Prims.unit) (_: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(179,8-179,33): st
; @Pulse.Lib.Trade.fst(179,8-179,33): Tm_ST
; @Pulse.Lib.Trade.fst(179,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(179,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(179,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(179,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(178,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(178,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(177,6-182,7): check_bind
; @Pulse.Lib.Trade.fst(177,6-182,7): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(177,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(174,4-185,5): check_bind
; @Pulse.Lib.Trade.fst(174,4-185,5): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): check_bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(173,2-187,3): check_bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_Bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.is_send_across_trade] (...)’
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
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4))
       (HasType @x7 Pulse.Lib.Loc.loc_id)
       (HasType @x8 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit)
       (HasType @x16 Prims.unit)
       (HasType @x17 Prims.unit))
      ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(179,8-179,15)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(179,8-179,15)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(179,8-179,15)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x2))))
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

; QUERY ID: (Pulse.Lib.Trade.is_send_across_trade, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (i1: Pulse.Lib.Send.is_send_across g p1)
;   (i2: Pulse.Lib.Send.is_send_across g p2) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{g l1 == g l'}) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_: Prims.unit) (__: Prims.unit) (__: Prims.unit) (__: Prims.unit) (_: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(178,8-178,18): st
; @Pulse.Lib.Trade.fst(178,8-178,18): Tm_ST
; @Pulse.Lib.Trade.fst(178,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(178,8-181,19): check_bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_Bind
; @Pulse.Lib.Trade.fst(178,8-181,19): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(177,6-182,7): check_bind
; @Pulse.Lib.Trade.fst(177,6-182,7): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(177,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(174,4-185,5): check_bind
; @Pulse.Lib.Trade.fst(174,4-185,5): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): check_bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(173,2-187,3): check_bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_Bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.is_send_across_trade] (...)’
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
      (@x16 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4))
       (HasType @x7 Pulse.Lib.Loc.loc_id)
       (HasType @x8 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit)
       (HasType @x16 Prims.unit))
      ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(178,8-178,15)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(178,8-178,15)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(178,8-178,15)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x2))))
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

; QUERY ID: (Pulse.Lib.Trade.is_send_across_trade, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.loc (Term) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_slprop () Term)
(declare-fun Pulse.Lib.Trade.trade (Term Term Term) Term)
(declare-fun Pulse.Lib.Trade.trade_elim_exists (Term Term Term Term) Term)
(declare-fun Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f (Term Term Term) Term)
(declare-fun Tm_abs_3f16b1a7c65fbc40072987c5941f052d (Term Term) Term)
; p: slprop -> slprop
(declare-fun Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c () Term)
(declare-fun Tm_refine_871d4c483a400b90d0aaa19c61422280 () Term)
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
; Equation for Pulse.Lib.Trade.trade
;;; Fact-ids: Name Pulse.Lib.Trade.trade; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(29,4-29,9); use=Pulse.Lib.Trade.fst(29,4-29,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Trade.trade @x0 @x1 @x2)
     (Pulse.Lib.Core.op_exists_Star
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      Pulse.Lib.Core.slprop
      (Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Trade.trade @x0 @x1 @x2))
    :qid defn_equation_Pulse.Lib.Trade.trade))
  :named defn_equation_Pulse.Lib.Trade.trade))
; Equation for Pulse.Lib.Core.timeless_slprop
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.timeless_slprop Tm_refine_871d4c483a400b90d0aaa19c61422280)
  :named equation_Pulse.Lib.Core.timeless_slprop))
; Equation for Pulse.Lib.Trade.trade
;;; Fact-ids: Name Pulse.Lib.Trade.trade; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(29,4-29,9); use=Pulse.Lib.Trade.fst(29,4-29,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (Pulse.Lib.Trade.trade @x0 @x1 @x2))
     ;; def=Pulse.Lib.Trade.fst(30,2-30,62); use=Pulse.Lib.Trade.fst(30,2-30,62)
     (Valid
      ;; def=Pulse.Lib.Trade.fst(30,2-30,62); use=Pulse.Lib.Trade.fst(30,2-30,62)
      (Pulse.Lib.Core.op_exists_Star
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       Pulse.Lib.Core.slprop
       (Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f @x0 @x1 @x2))))
    :pattern ((Pulse.Lib.Trade.trade @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Trade.trade))
  :named equation_Pulse.Lib.Trade.trade))
; Equation for Pulse.Lib.Trade.trade_elim_exists
;;; Fact-ids: Name Pulse.Lib.Trade.trade_elim_exists; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(26,4-26,21); use=Pulse.Lib.Trade.fst(26,4-26,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Trade.trade_elim_exists @x0 @x1 @x2 @x3)
     (Pulse.Lib.Core.pure
      (FStar.Nonempty.nonempty
       (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (Pulse.Lib.Trade.trade_elim_t @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.Lib.Trade.trade_elim_exists @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Trade.trade_elim_exists))
  :named equation_Pulse.Lib.Trade.trade_elim_exists))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.timeless_slprop))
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
; interpretation_Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f
;;; Fact-ids: Name Pulse.Lib.Trade.trade; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(30,17-30,62); use=Pulse.Lib.Trade.fst(30,17-30,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star @x0 (Pulse.Lib.Trade.trade_elim_exists @x1 @x2 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f))
  :named interpretation_Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f))
; interpretation_Tm_abs_3f16b1a7c65fbc40072987c5941f052d
;;; Fact-ids: Name Pulse.Lib.Core.on_intro; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(531,69-531,84); use=Pulse.Lib.Core.fsti(531,69-531,84)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_3f16b1a7c65fbc40072987c5941f052d @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x1) (Pulse.Lib.Core.on @x1 @x2)))
    :pattern ((ApplyTT (Tm_abs_3f16b1a7c65fbc40072987c5941f052d @x1 @x2) @x0))
    :qid interpretation_Tm_abs_3f16b1a7c65fbc40072987c5941f052d))
  :named interpretation_Tm_abs_3f16b1a7c65fbc40072987c5941f052d))
; kinding_Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c
;;; Fact-ids: Name Pulse.Lib.Core.later; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c))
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
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_refine_871d4c483a400b90d0aaa19c61422280
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.loc; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(524,4-524,7); use=Pulse.Lib.Core.fsti(524,4-524,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     (HasType (Pulse.Lib.Core.loc @x0) Pulse.Lib.Core.timeless_slprop))
    :pattern ((Pulse.Lib.Core.loc @x0))
    :qid typing_Pulse.Lib.Core.loc))
  :named typing_Pulse.Lib.Core.loc))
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.timeless_slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Trade.trade; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(29,4-29,9); use=Pulse.Lib.Trade.fst(29,4-29,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.inames)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Trade.trade @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Trade.trade @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Trade.trade))
  :named typing_Pulse.Lib.Trade.trade))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Trade.trade_elim_exists; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(26,4-26,21); use=Pulse.Lib.Trade.fst(26,4-26,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.inames)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop)
      (HasType @x3 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Trade.trade_elim_exists @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Trade.trade_elim_exists @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Trade.trade_elim_exists))
  :named typing_Pulse.Lib.Trade.trade_elim_exists))
; typing_Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f
;;; Fact-ids: Name Pulse.Lib.Trade.trade; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fst(30,17-30,62); use=Pulse.Lib.Trade.fst(30,17-30,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f @x0 @x1 @x2)
     Tm_arrow_ce556e80d4dd4069c8f72bdb6bd4570c)
    :pattern ((Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f @x0 @x1 @x2))
    :qid typing_Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f))
  :named typing_Tm_abs_2c7c90b24bbaaba374fb1fafe5c4209f))
; typing_Tm_abs_3f16b1a7c65fbc40072987c5941f052d
;;; Fact-ids: Name Pulse.Lib.Core.on_intro; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(531,69-531,84); use=Pulse.Lib.Core.fsti(531,69-531,84)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_3f16b1a7c65fbc40072987c5941f052d @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_3f16b1a7c65fbc40072987c5941f052d @x0 @x1))
    :qid typing_Tm_abs_3f16b1a7c65fbc40072987c5941f052d))
  :named typing_Tm_abs_3f16b1a7c65fbc40072987c5941f052d))
(push) ;; push{1
(declare-fun label_1 () Bool)




; _: unit   -> ghost fn        requires loc l1 ** on l1 p1 ** on l1 (trade p1 p2)        opens is        ensures loc l1 ** on l1 p2
(declare-fun Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 (Term Term Term Term) Term)
; kinding_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Trade.fst(177,6-177,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
  :named kinding_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Trade.fst(177,6-177,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
; interpretation_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Trade.fst(177,6-177,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Trade.fst(177,6-177,23)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Core.loc @x2)
            (Pulse.Lib.Core.op_Star_Star
             (Pulse.Lib.Core.on @x2 @x3)
             (Pulse.Lib.Core.on @x2 (Pulse.Lib.Trade.trade @x1 @x3 @x4))))
           (Tm_abs_3f16b1a7c65fbc40072987c5941f052d @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
; __: unit -> _: unit   -> ghost fn        requires loc l1 ** on l1 p1 ** on l1 (trade p1 p2)        opens is        ensures loc l1 ** on l1 p2
(declare-fun Tm_arrow_4edda434bc45d9324e816489479b0d7c (Term Term Term Term) Term)
; kinding_Tm_arrow_4edda434bc45d9324e816489479b0d7c
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
  :named kinding_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
; interpretation_Tm_arrow_4edda434bc45d9324e816489479b0d7c
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x1 @x2 @x3 @x4))
     (and
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_4edda434bc45d9324e816489479b0d7c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (i1: Pulse.Lib.Send.is_send_across g p1)
;   (i2: Pulse.Lib.Send.is_send_across g p2) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{g l1 == g l'}) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_: Prims.unit) (__: Prims.unit) (__: Prims.unit)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires
;              Pulse.Lib.Core.loc l1 **
;              Pulse.Lib.Core.on l1 p1 ** Pulse.Lib.Core.on l1 (Pulse.Lib.Trade.trade p1 p2)
;            opens is
;            ensures Pulse.Lib.Core.loc l1 ** Pulse.Lib.Core.on l1 p2)) (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(184,6-184,16): st
; @Pulse.Lib.Trade.fst(184,6-184,16): Tm_ST
; @Pulse.Lib.Trade.fst(184,6-184,16): Tm_Return
; @Pulse.Lib.Trade.fst(183,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(183,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(183,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(183,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(177,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-182,7): check_bind
; @Pulse.Lib.Trade.fst(177,6-182,7): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(177,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(174,4-185,5): check_bind
; @Pulse.Lib.Trade.fst(174,4-185,5): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): check_bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(173,2-187,3): check_bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_Bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.is_send_across_trade] (...)’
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
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4))
       (HasType @x7 Pulse.Lib.Loc.loc_id)
       (HasType @x8 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit)
       (HasType @x15 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x2 @x7 @x3 @x4))
       (HasType @x16 Prims.unit)
       (HasType @x17 Prims.unit))
      ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(184,6-184,13)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(184,6-184,13)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(532,34-532,44); use=Pulse.Lib.Trade.fst(184,6-184,13)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x2))))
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

; QUERY ID: (Pulse.Lib.Trade.is_send_across_trade, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




; _: unit   -> ghost fn        requires loc l1 ** on l1 p1 ** on l1 (trade p1 p2)        opens is        ensures loc l1 ** on l1 p2
(declare-fun Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 (Term Term Term Term) Term)
; kinding_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Trade.fst(177,6-177,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
  :named kinding_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Trade.fst(177,6-177,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
; interpretation_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Trade.fst(177,6-177,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Trade.fst(177,6-177,23)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Core.loc @x2)
            (Pulse.Lib.Core.op_Star_Star
             (Pulse.Lib.Core.on @x2 @x3)
             (Pulse.Lib.Core.on @x2 (Pulse.Lib.Trade.trade @x1 @x3 @x4))))
           (Tm_abs_3f16b1a7c65fbc40072987c5941f052d @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7))
; __: unit -> _: unit   -> ghost fn        requires loc l1 ** on l1 p1 ** on l1 (trade p1 p2)        opens is        ensures loc l1 ** on l1 p2
(declare-fun Tm_arrow_4edda434bc45d9324e816489479b0d7c (Term Term Term Term) Term)
; kinding_Tm_arrow_4edda434bc45d9324e816489479b0d7c
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
  :named kinding_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Trade_pre_typing_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
  :named Pulse.Lib.Trade_pre_typing_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
; interpretation_Tm_arrow_4edda434bc45d9324e816489479b0d7c
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x1 @x2 @x3 @x4))
     (and
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_70a08f78b5f42a118f7b92036c52f2e7 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Trade_interpretation_Tm_arrow_4edda434bc45d9324e816489479b0d7c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Trade_interpretation_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
  :named Pulse.Lib.Trade_interpretation_Tm_arrow_4edda434bc45d9324e816489479b0d7c))
; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (i1: Pulse.Lib.Send.is_send_across g p1)
;   (i2: Pulse.Lib.Send.is_send_across g p2) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{g l1 == g l'}) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_: Prims.unit) (__: Prims.unit) (__: Prims.unit)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires
;              Pulse.Lib.Core.loc l1 **
;              Pulse.Lib.Core.on l1 p1 ** Pulse.Lib.Core.on l1 (Pulse.Lib.Trade.trade p1 p2)
;            opens is
;            ensures Pulse.Lib.Core.loc l1 ** Pulse.Lib.Core.on l1 p2)) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(183,6-183,14): st
; @Pulse.Lib.Trade.fst(183,6-183,14): Tm_ST
; @Pulse.Lib.Trade.fst(183,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(183,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(183,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(183,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(177,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-182,7): check_bind
; @Pulse.Lib.Trade.fst(177,6-182,7): Tm_Bind
; @Pulse.Lib.Trade.fst(177,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(177,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(174,4-185,5): check_bind
; @Pulse.Lib.Trade.fst(174,4-185,5): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): check_bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(173,2-187,3): check_bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_Bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.is_send_across_trade] (...)’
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
      (@x16 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4))
       (HasType @x7 Pulse.Lib.Loc.loc_id)
       (HasType @x8 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit)
       (HasType @x15 (Tm_arrow_4edda434bc45d9324e816489479b0d7c @x2 @x7 @x3 @x4))
       (HasType @x16 Prims.unit))
      ;; def=Pulse.Lib.Send.fsti(30,58-30,68); use=Pulse.Lib.Send.fsti(30,58-30,68)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fsti(30,58-30,68); use=Pulse.Lib.Send.fsti(30,58-30,68)
       (Valid
        ;; def=Pulse.Lib.Send.fsti(30,58-30,68); use=Pulse.Lib.Send.fsti(30,58-30,68)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x2))))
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

; QUERY ID: (Pulse.Lib.Trade.is_send_across_trade, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (i1: Pulse.Lib.Send.is_send_across g p1)
;   (i2: Pulse.Lib.Send.is_send_across g p2) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{g l1 == g l'}) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(176,6-176,14): st
; @Pulse.Lib.Trade.fst(176,6-176,14): Tm_ST
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(176,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(176,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(174,4-185,5): check_bind
; @Pulse.Lib.Trade.fst(174,4-185,5): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): check_bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(173,2-187,3): check_bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_Bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.is_send_across_trade] (...)’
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
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4))
       (HasType @x7 Pulse.Lib.Loc.loc_id)
       (HasType @x8 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit))
      ;; def=Pulse.Lib.Send.fsti(30,58-30,68); use=Pulse.Lib.Send.fsti(30,58-30,68)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fsti(30,58-30,68); use=Pulse.Lib.Send.fsti(30,58-30,68)
       (Valid
        ;; def=Pulse.Lib.Send.fsti(30,58-30,68); use=Pulse.Lib.Send.fsti(30,58-30,68)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x2))))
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

; QUERY ID: (Pulse.Lib.Trade.is_send_across_trade, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop) (p2: Pulse.Lib.Core.slprop) (i1: Pulse.Lib.Send.is_send_across g p1)
;   (i2: Pulse.Lib.Send.is_send_across g p2) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{g l1 == g l'}) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.fst(175,6-175,17): st
; @Pulse.Lib.Trade.fst(175,6-175,17): Tm_ST
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): check_bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_Bind
; @Pulse.Lib.Trade.fst(175,6-184,17): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(174,4-185,5): check_bind
; @Pulse.Lib.Trade.fst(174,4-185,5): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): check_bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_Bind
; @Pulse.Lib.Trade.fst(174,4-186,31): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.fst(173,2-187,3): check_bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_Bind
; @Pulse.Lib.Trade.fst(173,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.is_send_across_trade] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.inames)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4))
       (HasType @x7 Pulse.Lib.Loc.loc_id)
       (HasType @x8 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit))
      ;; def=Pulse.Lib.Core.fsti(531,35-531,45); use=Pulse.Lib.Trade.fst(175,6-175,14)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(531,35-531,45); use=Pulse.Lib.Trade.fst(175,6-175,14)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(531,35-531,45); use=Pulse.Lib.Trade.fst(175,6-175,14)
        (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x2))))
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

; QUERY ID: (Pulse.Lib.Trade.is_send_across_trade, 8)
; STATUS: unsat
