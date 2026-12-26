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
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.stt_ghost (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun Pulse.Lib.Send.anywhere (Term) Term)
(declare-fun Pulse.Lib.Send.anywhere@tok () Term)
(declare-fun Pulse.Lib.Send.is_send_across (Term Term Term) Term)
(declare-fun Pulse.Lib.Send.placeless (Term) Term)
(declare-fun Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 (Term Term) Term)
; _: loc_id -> b
(declare-fun Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e (Term) Term)
; l: loc_id -> unit
(declare-fun Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942 () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; l: loc_id -> l': loc_id{g l == g l'}   -> ghost fn        requires on l p        ensures on l' p
(declare-fun Tm_arrow_98df6b662e2a6f23d0631625934df29a (Term Term) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_f8054487d11620960cfe08a12ee2a7a5 (Term Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Send.placeless; Namespace Pulse.Lib.Send
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Send.anywhere@tok))
  :named @kick_partial_app_8fcaf3638582e9798d7734236e934e0c))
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
; interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,29-32,41); use=Pulse.Lib.Send.fsti(32,29-32,41)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942)
     (and
      ;; def=Pulse.Lib.Send.fsti(32,29-32,41); use=Pulse.Lib.Send.fsti(32,29-32,41)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Lib.Loc.loc_id) (HasType (ApplyTT @x0 @x1) Prims.unit))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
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
; Equation for Pulse.Lib.Send.placeless
;;; Fact-ids: Name Pulse.Lib.Send.placeless; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(35,5-35,14); use=Pulse.Lib.Send.fsti(35,5-35,14)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Send.placeless @x0)
     (Pulse.Lib.Send.is_send_across Prims.unit Pulse.Lib.Send.anywhere@tok @x0))
    :pattern ((Pulse.Lib.Send.placeless @x0))
    :qid equation_Pulse.Lib.Send.placeless))
  :named equation_Pulse.Lib.Send.placeless))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Send.anywhere@tok Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
     ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.Send.anywhere@tok @x1) (Pulse.Lib.Send.anywhere @x1))
       :pattern ((Pulse.Lib.Send.anywhere @x1))
       :qid function_token_typing_Pulse.Lib.Send.anywhere.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Send.anywhere@tok))
    :qid function_token_typing_Pulse.Lib.Send.anywhere))
  :named function_token_typing_Pulse.Lib.Send.anywhere))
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
; kinding_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! (HasType Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942 (Tm_type U_zero))
  :named kinding_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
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
; kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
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
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Send.anywhere@tok @x0) (Pulse.Lib.Send.anywhere @x0))
    :pattern ((ApplyTT Pulse.Lib.Send.anywhere@tok @x0))
    :qid token_correspondence_Pulse.Lib.Send.anywhere))
  :named token_correspondence_Pulse.Lib.Send.anywhere))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType (Pulse.Lib.Send.anywhere @x0) Prims.unit))
    :pattern ((Pulse.Lib.Send.anywhere @x0))
    :qid typing_Pulse.Lib.Send.anywhere))
  :named typing_Pulse.Lib.Send.anywhere))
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
;;; Fact-ids: Name Pulse.Lib.Send.placeless; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(35,5-35,14); use=Pulse.Lib.Send.fsti(35,5-35,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType
      (Pulse.Lib.Send.placeless @x0)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Send.placeless @x0))
    :qid typing_Pulse.Lib.Send.placeless))
  :named typing_Pulse.Lib.Send.placeless))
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
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (inst: Pulse.Lib.Send.placeless p)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: Pulse.Lib.Loc.loc_id).
;   Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l2
; Context: While encoding a query
; @Pulse.Lib.Send.fst(27,2-27,6): core_check_term_at_type
; @Pulse.Lib.Send.fst(27,2-27,12): st
; @Pulse.Lib.Send.fst(27,2-27,12): Tm_ST
; @Pulse.Lib.Send.fst(27,2-27,12): Tm_Return
; @Pulse.Lib.Send.fst(27,2-27,12): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_move] (...)’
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
       (HasType @x1 (Pulse.Lib.Send.placeless @x0))
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Loc.loc_id))
      ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
       (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x3))))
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

; QUERY ID: (Pulse.Lib.Send.placeless_move, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.on_on_eq (Term Term Term) Term)
(declare-fun Tm_refine_c31ef87338cbfc23094e9372c304f7b5 (Term Term Term) Term)
; haseq for Tm_refine_c31ef87338cbfc23094e9372c304f7b5
;;; Fact-ids: Name Pulse.Lib.Core.on_on_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(541,30-541,58); use=Pulse.Lib.Core.fsti(541,30-541,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x0 @x1 @x2))))
    :qid haseqTm_refine_c31ef87338cbfc23094e9372c304f7b5))
  :named haseqTm_refine_c31ef87338cbfc23094e9372c304f7b5))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.on_on_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(541,30-541,58); use=Pulse.Lib.Core.fsti(541,30-541,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(541,30-541,58); use=Pulse.Lib.Core.fsti(541,30-541,58)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.on @x3 @x4)) (Pulse.Lib.Core.on @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c31ef87338cbfc23094e9372c304f7b5))
  :named refinement_interpretation_Tm_refine_c31ef87338cbfc23094e9372c304f7b5))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.on_on_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(541,30-541,58); use=Pulse.Lib.Core.fsti(541,30-541,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c31ef87338cbfc23094e9372c304f7b5))
  :named refinement_kinding_Tm_refine_c31ef87338cbfc23094e9372c304f7b5))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on_on_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(541,4-541,12); use=Pulse.Lib.Core.fsti(541,4-541,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Loc.loc_id)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Core.on_on_eq @x0 @x1 @x2)
      (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Core.on_on_eq @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Core.on_on_eq))
  :named typing_Pulse.Lib.Core.on_on_eq))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))

(declare-fun Tm_refine_28815775b5ae92fe1df5bd60843c01b2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(49,11-49,17); use=Pulse.Lib.Send.fst(49,2-49,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named refinement_kinding_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(49,11-49,17); use=Pulse.Lib.Send.fst(49,2-49,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(49,11-49,17); use=Pulse.Lib.Send.fst(49,2-49,17)
      (= @x2 (Pulse.Lib.Core.on_on_eq @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named refinement_interpretation_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
; haseq for Tm_refine_28815775b5ae92fe1df5bd60843c01b2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(49,11-49,17); use=Pulse.Lib.Send.fst(49,2-49,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named haseqTm_refine_28815775b5ae92fe1df5bd60843c01b2))
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Pulse.Lib.Core.slprop)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__: Prims.squash (Pulse.Lib.Core.on l1 (Pulse.Lib.Core.on l p) == Pulse.Lib.Core.on l p))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_on_eq l1 l p)).
;   Pulse.Lib.Core.on l1 (Pulse.Lib.Core.on l p) == Pulse.Lib.Core.on l p
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_on] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
       (HasType @x4 (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x2 @x0 @x1))
       (HasType @x5 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x4 @x2 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(49,27-49,47); use=Pulse.Lib.Send.fst(49,27-49,47)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(49,27-49,47); use=Pulse.Lib.Send.fst(49,27-49,47)
       (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.on @x0 @x1)) (Pulse.Lib.Core.on @x0 @x1))))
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

; QUERY ID: (Pulse.Lib.Send.placeless_on, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))

(declare-fun Tm_refine_28815775b5ae92fe1df5bd60843c01b2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(49,11-49,17); use=Pulse.Lib.Send.fst(49,2-49,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named refinement_kinding_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(49,11-49,17); use=Pulse.Lib.Send.fst(49,2-49,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(49,11-49,17); use=Pulse.Lib.Send.fst(49,2-49,17)
      (= @x2 (Pulse.Lib.Core.on_on_eq @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named refinement_interpretation_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
; haseq for Tm_refine_28815775b5ae92fe1df5bd60843c01b2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(49,11-49,17); use=Pulse.Lib.Send.fst(49,2-49,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named haseqTm_refine_28815775b5ae92fe1df5bd60843c01b2))


; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Pulse.Lib.Core.slprop)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__: Prims.squash (Pulse.Lib.Core.on l1 (Pulse.Lib.Core.on l p) == Pulse.Lib.Core.on l p))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_on_eq l1 l p))
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Core.on l2 (Pulse.Lib.Core.on l p) == Pulse.Lib.Core.on l p))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_on_eq l2 l p)).
;   Pulse.Lib.Core.on l p == Pulse.Lib.Core.on l2 (Pulse.Lib.Core.on l p)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_on] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
       (HasType @x4 (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x2 @x0 @x1))
       (HasType @x5 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x4 @x2 @x0 @x1))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x3 @x0 @x1))
       (HasType @x8 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x7 @x3 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(50,27-50,39); use=Pulse.Lib.Send.fst(50,27-50,39)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(50,27-50,39); use=Pulse.Lib.Send.fst(50,27-50,39)
       (= (Pulse.Lib.Core.on @x0 @x1) (Pulse.Lib.Core.on @x3 (Pulse.Lib.Core.on @x0 @x1)))))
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

; QUERY ID: (Pulse.Lib.Send.placeless_on, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Pulse.Lib.Core.loc (Term) Term)
(declare-fun Pulse.Lib.Core.on_loc_eq (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Pulse.Lib.Core.stt (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.timeless_slprop () Term)
(declare-fun Tm_refine_4a6238c535b59c160aef3880efa35e97 (Term Term) Term)
(declare-fun Tm_refine_871d4c483a400b90d0aaa19c61422280 () Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Pulse.Lib.Core.timeless_slprop
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.timeless_slprop Tm_refine_871d4c483a400b90d0aaa19c61422280)
  :named equation_Pulse.Lib.Core.timeless_slprop))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.timeless_slprop))
; haseq for Tm_refine_4a6238c535b59c160aef3880efa35e97
;;; Fact-ids: Name Pulse.Lib.Core.on_loc_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Core.fsti(542,29-542,64)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4a6238c535b59c160aef3880efa35e97 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4a6238c535b59c160aef3880efa35e97 @x0 @x1))))
    :qid haseqTm_refine_4a6238c535b59c160aef3880efa35e97))
  :named haseqTm_refine_4a6238c535b59c160aef3880efa35e97))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.on_loc_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Core.fsti(542,29-542,64)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4a6238c535b59c160aef3880efa35e97 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Core.fsti(542,29-542,64)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x3))
       (Pulse.Lib.Core.pure (Prims.eq2 U_zero Pulse.Lib.Loc.loc_id @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4a6238c535b59c160aef3880efa35e97 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4a6238c535b59c160aef3880efa35e97))
  :named refinement_interpretation_Tm_refine_4a6238c535b59c160aef3880efa35e97))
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
;;; Fact-ids: Name Pulse.Lib.Core.on_loc_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Core.fsti(542,29-542,64)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4a6238c535b59c160aef3880efa35e97 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4a6238c535b59c160aef3880efa35e97 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4a6238c535b59c160aef3880efa35e97))
  :named refinement_kinding_Tm_refine_4a6238c535b59c160aef3880efa35e97))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_refine_871d4c483a400b90d0aaa19c61422280
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Pulse.Lib.Core.on_loc_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,4-542,13); use=Pulse.Lib.Core.fsti(542,4-542,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 Pulse.Lib.Loc.loc_id))
     (HasType
      (Pulse.Lib.Core.on_loc_eq @x0 @x1)
      (Tm_refine_4a6238c535b59c160aef3880efa35e97 @x0 @x1)))
    :pattern ((Pulse.Lib.Core.on_loc_eq @x0 @x1))
    :qid typing_Pulse.Lib.Core.on_loc_eq))
  :named typing_Pulse.Lib.Core.on_loc_eq))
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
;;; Fact-ids: Name Pulse.Lib.Core.pure; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(81,4-81,8); use=Pulse.Lib.Core.fsti(81,4-81,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Pulse.Lib.Core.pure @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.pure @x0))
    :qid typing_Pulse.Lib.Core.pure))
  :named typing_Pulse.Lib.Core.pure))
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.timeless_slprop))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(58,26-58,50); use=Pulse.Lib.Send.fst(58,26-58,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(58,26-58,50); use=Pulse.Lib.Send.fst(58,26-58,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(58,26-58,50); use=Pulse.Lib.Send.fst(58,26-58,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(58,26-58,50); use=Pulse.Lib.Send.fst(58,26-58,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,47-59,62); use=Pulse.Lib.Send.fst(59,47-59,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,47-59,62); use=Pulse.Lib.Send.fst(59,47-59,62)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> fn        requires loc l ** pre        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_be459e7f401e73708ad148a0b6f6f361 (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_be459e7f401e73708ad148a0b6f6f361
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,8-59,19); use=Pulse.Lib.Send.fst(59,8-59,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
  :named kinding_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,8-59,19); use=Pulse.Lib.Send.fst(59,8-59,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
; interpretation_Tm_arrow_be459e7f401e73708ad148a0b6f6f361
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,8-59,19); use=Pulse.Lib.Send.fst(59,8-59,19)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=Pulse.Lib.Send.fst(59,8-59,19); use=Pulse.Lib.Send.fst(59,8-59,19)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 Prims.unit)
         (HasType
          (ApplyTT @x0 @x6)
          (Pulse.Lib.Core.stt
           @u1
           @x2
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) @x4)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x3 @x5))))
        :pattern ((ApplyTT @x0 @x6))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_be459e7f401e73708ad148a0b6f6f361.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u1 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(64,2-64,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(64,2-64,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(64,2-64,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(64,2-64,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(64,12-64,15); use=Pulse.Lib.Send.fst(64,2-64,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(64,12-64,15); use=Pulse.Lib.Send.fst(64,2-64,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(64,12-64,15); use=Pulse.Lib.Send.fst(64,2-64,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(64,12-64,15); use=Pulse.Lib.Send.fst(64,2-64,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop))
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> fn
;            requires Pulse.Lib.Core.loc l ** pre
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)).
;   Pulse.Lib.Core.pure Prims.l_True == Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.impersonate] (...)’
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
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x3 a))
       (HasType @x6 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 a @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1)))
      ;; def=Pulse.Lib.Send.fst(64,25-64,44); use=Pulse.Lib.Send.fst(64,25-64,44)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(64,25-64,44); use=Pulse.Lib.Send.fst(64,25-64,44)
       (= (Pulse.Lib.Core.pure Prims.l_True) (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.loc @x1)))))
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

; QUERY ID: (Pulse.Lib.Send.impersonate, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.on_star_eq (Term Term Term) Term)
(declare-fun Tm_refine_b6687f548680b6dcb6ea777d854f4e37 (Term Term Term) Term)
; haseq for Tm_refine_b6687f548680b6dcb6ea777d854f4e37
;;; Fact-ids: Name Pulse.Lib.Core.on_star_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Core.fsti(540,30-540,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x0 @x1 @x2))))
    :qid haseqTm_refine_b6687f548680b6dcb6ea777d854f4e37))
  :named haseqTm_refine_b6687f548680b6dcb6ea777d854f4e37))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.on_star_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Core.fsti(540,30-540,65)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Core.fsti(540,30-540,65)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star @x3 @x4))
       (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.on @x2 @x3) (Pulse.Lib.Core.on @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b6687f548680b6dcb6ea777d854f4e37))
  :named refinement_interpretation_Tm_refine_b6687f548680b6dcb6ea777d854f4e37))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.on_star_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Core.fsti(540,30-540,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b6687f548680b6dcb6ea777d854f4e37))
  :named refinement_kinding_Tm_refine_b6687f548680b6dcb6ea777d854f4e37))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on_star_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,4-540,14); use=Pulse.Lib.Core.fsti(540,4-540,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Core.on_star_eq @x0 @x1 @x2)
      (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Core.on_star_eq @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Core.on_star_eq))
  :named typing_Pulse.Lib.Core.on_star_eq))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(58,26-58,50); use=Pulse.Lib.Send.fst(58,26-58,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(58,26-58,50); use=Pulse.Lib.Send.fst(58,26-58,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(58,26-58,50); use=Pulse.Lib.Send.fst(58,26-58,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(58,26-58,50); use=Pulse.Lib.Send.fst(58,26-58,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,47-59,62); use=Pulse.Lib.Send.fst(59,47-59,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,47-59,62); use=Pulse.Lib.Send.fst(59,47-59,62)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> fn        requires loc l ** pre        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_be459e7f401e73708ad148a0b6f6f361 (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_be459e7f401e73708ad148a0b6f6f361
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,8-59,19); use=Pulse.Lib.Send.fst(59,8-59,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
  :named kinding_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,8-59,19); use=Pulse.Lib.Send.fst(59,8-59,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
; interpretation_Tm_arrow_be459e7f401e73708ad148a0b6f6f361
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(59,8-59,19); use=Pulse.Lib.Send.fst(59,8-59,19)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=Pulse.Lib.Send.fst(59,8-59,19); use=Pulse.Lib.Send.fst(59,8-59,19)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 Prims.unit)
         (HasType
          (ApplyTT @x0 @x6)
          (Pulse.Lib.Core.stt
           @u1
           @x2
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) @x4)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x3 @x5))))
        :pattern ((ApplyTT @x0 @x6))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_be459e7f401e73708ad148a0b6f6f361.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 @u1 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_be459e7f401e73708ad148a0b6f6f361))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(64,2-64,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(64,2-64,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(64,2-64,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(64,2-64,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(64,12-64,15); use=Pulse.Lib.Send.fst(64,2-64,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(64,12-64,15); use=Pulse.Lib.Send.fst(64,2-64,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(64,12-64,15); use=Pulse.Lib.Send.fst(64,2-64,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(64,12-64,15); use=Pulse.Lib.Send.fst(64,2-64,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(66,2-66,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(66,2-66,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(66,2-66,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(66,2-66,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(66,13-66,26); use=Pulse.Lib.Send.fst(66,2-66,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(66,13-66,26); use=Pulse.Lib.Send.fst(66,2-66,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(66,13-66,26); use=Pulse.Lib.Send.fst(66,2-66,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(66,13-66,26); use=Pulse.Lib.Send.fst(66,2-66,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; Encoding query formula : forall (a: Type) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> fn
;            requires Pulse.Lib.Core.loc l ** pre
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)).
;   Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre ==
;   Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x3 a))
       (HasType @x6 (Tm_arrow_be459e7f401e73708ad148a0b6f6f361 a @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x1 @x2))
       (HasType @x12 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x11 @x1 @x2)))
      ;; def=Pulse.Lib.Send.fst(66,36-66,66); use=Pulse.Lib.Send.fst(66,36-66,66)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(66,36-66,66); use=Pulse.Lib.Send.fst(66,36-66,66)
       (=
        (Pulse.Lib.Core.op_Star_Star
         (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.loc @x1))
         (Pulse.Lib.Core.on @x1 @x2))
        (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x1) @x2)))))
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

; QUERY ID: (Pulse.Lib.Send.impersonate, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.stt_atomic (Universe Term Term Term Term Term) Term)
; Constructor
(declare-fun PulseCore.Observability.Neutral () Term)
; data constructor proxy: PulseCore.Observability.Neutral
(declare-fun PulseCore.Observability.Neutral@tok () Term)
; Constructor
(declare-fun PulseCore.Observability.Observable () Term)
; data constructor proxy: PulseCore.Observability.Observable
(declare-fun PulseCore.Observability.Observable@tok () Term)
; Constructor
(declare-fun PulseCore.Observability.observability () Term)
; Discriminator definition
(define-fun is-PulseCore.Observability.Neutral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 PulseCore.Observability.Neutral)))
; Discriminator definition
(define-fun is-PulseCore.Observability.Observable ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 PulseCore.Observability.Observable)))
; Assumption: PulseCore.Observability.observability__uu___haseq
;;; Fact-ids: Name PulseCore.Observability.observability__uu___haseq; Namespace PulseCore.Observability
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.Observability.observability))
  :named assumption_PulseCore.Observability.observability__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= 107 (Term_constr_id PulseCore.Observability.Neutral))
  :named constructor_distinct_PulseCore.Observability.Neutral))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= 109 (Term_constr_id PulseCore.Observability.Observable))
  :named constructor_distinct_PulseCore.Observability.Observable))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= 101 (Term_constr_id PulseCore.Observability.observability))
  :named constructor_distinct_PulseCore.Observability.observability))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(32,4-32,11); use=PulseCore.Observability.fst(32,4-32,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Observability.Neutral PulseCore.Observability.observability)
    :pattern
     ((HasTypeFuel @u0 PulseCore.Observability.Neutral PulseCore.Observability.observability))
    :qid data_typing_intro_PulseCore.Observability.Neutral@tok))
  :named data_typing_intro_PulseCore.Observability.Neutral@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(33,4-33,14); use=PulseCore.Observability.fst(33,4-33,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Observability.Observable PulseCore.Observability.observability)
    :pattern
     ((HasTypeFuel @u0 PulseCore.Observability.Observable PulseCore.Observability.observability))
    :qid data_typing_intro_PulseCore.Observability.Observable@tok))
  :named data_typing_intro_PulseCore.Observability.Observable@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= PulseCore.Observability.Neutral@tok PulseCore.Observability.Neutral)
  :named equality_tok_PulseCore.Observability.Neutral@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (= PulseCore.Observability.Observable@tok PulseCore.Observability.Observable)
  :named equality_tok_PulseCore.Observability.Observable@tok))
; inversion axiom
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! ;; def=PulseCore.Observability.fst(31,5-31,18); use=PulseCore.Observability.fst(31,5-31,18)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 PulseCore.Observability.observability)
     (or (is-PulseCore.Observability.Neutral @x1) (is-PulseCore.Observability.Observable @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 PulseCore.Observability.observability))
    :qid fuel_guarded_inversion_PulseCore.Observability.observability))
  :named fuel_guarded_inversion_PulseCore.Observability.observability))
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (HasType PulseCore.Observability.observability (Tm_type U_zero))
  :named kinding_PulseCore.Observability.observability@tok))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.stt_atomic; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(353,4-353,14); use=Pulse.Lib.Core.fsti(353,4-353,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 PulseCore.Observability.observability)
      (HasType @x3 Pulse.Lib.Core.inames)
      (HasType @x4 Pulse.Lib.Core.slprop)
      (HasType @x5 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType
      (Pulse.Lib.Core.stt_atomic @u0 @x1 @x2 @x3 @x4 @x5)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :pattern ((Pulse.Lib.Core.stt_atomic @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.Core.stt_atomic))
  :named typing_Pulse.Lib.Core.stt_atomic))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (HasType PulseCore.Observability.Neutral@tok PulseCore.Observability.observability)
  :named typing_tok_PulseCore.Observability.Neutral@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (HasType PulseCore.Observability.Observable@tok PulseCore.Observability.observability)
  :named typing_tok_PulseCore.Observability.Observable@tok))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)).
;   Pulse.Lib.Core.pure Prims.l_True == Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2)))
      ;; def=Pulse.Lib.Send.fst(85,25-85,44); use=Pulse.Lib.Send.fst(85,25-85,44)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(85,25-85,44); use=Pulse.Lib.Send.fst(85,25-85,44)
       (= (Pulse.Lib.Core.pure Prims.l_True) (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)))))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)).
;   Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre ==
;   Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
       (HasType @x13 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x12 @x2 @x3)))
      ;; def=Pulse.Lib.Send.fst(87,36-87,66); use=Pulse.Lib.Send.fst(87,36-87,66)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(87,36-87,66); use=Pulse.Lib.Send.fst(87,36-87,66)
       (=
        (Pulse.Lib.Core.op_Star_Star
         (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
         (Pulse.Lib.Core.on @x2 @x3))
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)))))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.subset (Universe Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Pulse.Lib.Core.inames_subset (Term Term) Term)
(declare-fun Tm_abs_25c2722fb7d0796d73767f0e9122061a (Term Universe Term) Term)
(declare-fun Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 (Term Universe Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a
;;; Fact-ids: Name Pulse.Lib.Core.impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(549,34-549,40); use=Pulse.Lib.Core.fsti(549,34-549,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x1 @u2 @x3) @x0) (ApplyTT @x3 @x0))
    :pattern ((ApplyTT (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
  :named interpretation_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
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
; typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a
;;; Fact-ids: Name Pulse.Lib.Core.impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(549,34-549,40); use=Pulse.Lib.Core.fsti(549,34-549,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 @u1 @x2)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_25c2722fb7d0796d73767f0e9122061a @x0 @u1 @x2))
    :qid typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
  :named typing_Tm_abs_25c2722fb7d0796d73767f0e9122061a))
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

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))


; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures post x
(declare-fun Tm_arrow_9f3100f556a5b7252460925d0846011d (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_9f3100f556a5b7252460925d0846011d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(88,10-88,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_9f3100f556a5b7252460925d0846011d @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_9f3100f556a5b7252460925d0846011d @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_9f3100f556a5b7252460925d0846011d))
  :named kinding_Tm_arrow_9f3100f556a5b7252460925d0846011d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(88,10-88,33)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9f3100f556a5b7252460925d0846011d @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_9f3100f556a5b7252460925d0846011d @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9f3100f556a5b7252460925d0846011d))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9f3100f556a5b7252460925d0846011d))
; interpretation_Tm_arrow_9f3100f556a5b7252460925d0846011d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(88,10-88,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9f3100f556a5b7252460925d0846011d @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(88,10-88,33)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x2 @u1 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9f3100f556a5b7252460925d0846011d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9f3100f556a5b7252460925d0846011d @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9f3100f556a5b7252460925d0846011d))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9f3100f556a5b7252460925d0846011d))
; __: unit -> _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures post x
(declare-fun Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
  :named kinding_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
; interpretation_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_arrow_9f3100f556a5b7252460925d0846011d @u1 @x2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)) (__: Prims.unit)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures post x)) (x: a) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(90,2-90,3): check_return
; @Pulse.Lib.Send.fst(90,2-90,3): Tm_Return
; @Pulse.Lib.Send.fst(89,2-90,3): check_bind
; @Pulse.Lib.Send.fst(89,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(89,2-90,3): check_bind
; @Pulse.Lib.Send.fst(89,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(87,84-90,3): check_bind
; @Pulse.Lib.Send.fst(87,84-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(87,84-90,3): check_bind
; @Pulse.Lib.Send.fst(87,84-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(87,84-90,3): check_bind
; @Pulse.Lib.Send.fst(87,84-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(87,28-87,83): check_bind
; @Pulse.Lib.Send.fst(87,28-87,83): Tm_Bind
; @Pulse.Lib.Send.fst(87,28-87,83): check_assert
; @Pulse.Lib.Send.fst(87,28-87,83): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(87,2-90,3): check_bind
; @Pulse.Lib.Send.fst(87,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_bind
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_assert
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
       (HasType @x13 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x12 @x2 @x3))
       (HasType @x14 Prims.unit)
       (HasType @x15 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x16 @x0)
       (HasType @x17 Prims.unit))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))


; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures post x
(declare-fun Tm_arrow_9f3100f556a5b7252460925d0846011d (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_9f3100f556a5b7252460925d0846011d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(88,10-88,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_9f3100f556a5b7252460925d0846011d @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_9f3100f556a5b7252460925d0846011d @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_9f3100f556a5b7252460925d0846011d))
  :named kinding_Tm_arrow_9f3100f556a5b7252460925d0846011d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(88,10-88,33)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9f3100f556a5b7252460925d0846011d @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_9f3100f556a5b7252460925d0846011d @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9f3100f556a5b7252460925d0846011d))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9f3100f556a5b7252460925d0846011d))
; interpretation_Tm_arrow_9f3100f556a5b7252460925d0846011d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(88,10-88,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9f3100f556a5b7252460925d0846011d @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(88,10-88,33)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x2 @u1 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9f3100f556a5b7252460925d0846011d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9f3100f556a5b7252460925d0846011d @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9f3100f556a5b7252460925d0846011d))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9f3100f556a5b7252460925d0846011d))
; __: unit -> _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures post x
(declare-fun Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
  :named kinding_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
; interpretation_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_arrow_9f3100f556a5b7252460925d0846011d @u1 @x2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)) (__: Prims.unit)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures post x)) (x: a).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(89,2-89,30): st
; @Pulse.Lib.Send.fst(89,2-89,30): Tm_ST
; @Pulse.Lib.Send.fst(89,2-90,3): check_bind
; @Pulse.Lib.Send.fst(89,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(89,2-90,3): check_bind
; @Pulse.Lib.Send.fst(89,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(87,84-90,3): check_bind
; @Pulse.Lib.Send.fst(87,84-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(87,84-90,3): check_bind
; @Pulse.Lib.Send.fst(87,84-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(87,84-90,3): check_bind
; @Pulse.Lib.Send.fst(87,84-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(87,28-87,83): check_bind
; @Pulse.Lib.Send.fst(87,28-87,83): Tm_Bind
; @Pulse.Lib.Send.fst(87,28-87,83): check_assert
; @Pulse.Lib.Send.fst(87,28-87,83): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(87,2-90,3): check_bind
; @Pulse.Lib.Send.fst(87,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_bind
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_assert
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
       (HasType @x13 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x12 @x2 @x3))
       (HasType @x14 Prims.unit)
       (HasType @x15 (Tm_arrow_433f5187aab1f2dbdcbb40def8c197b5 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x16 @x0))
      ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(89,2-89,19)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(89,2-89,19)
       (Valid
        ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(89,2-89,19)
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(87,13-87,26); use=Pulse.Lib.Send.fst(87,2-87,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(87,28-87,83): Tm_Rewrite
; @Pulse.Lib.Send.fst(87,28-87,83): check_bind
; @Pulse.Lib.Send.fst(87,28-87,83): Tm_Bind
; @Pulse.Lib.Send.fst(87,28-87,83): check_assert
; @Pulse.Lib.Send.fst(87,28-87,83): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(87,2-90,3): check_bind
; @Pulse.Lib.Send.fst(87,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_bind
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_assert
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
       (HasType @x13 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x12 @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(87,2-87,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.Send.fst(87,2-90,3): check_bind
; @Pulse.Lib.Send.fst(87,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_bind
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_assert
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(87,2-87,26): check_return
; @Pulse.Lib.Send.fst(87,2-87,26): Tm_Return
; @Pulse.Lib.Send.fst(87,2-90,3): check_bind
; @Pulse.Lib.Send.fst(87,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_bind
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_assert
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(86,2-86,26): st
; @Pulse.Lib.Send.fst(86,2-86,26): Tm_ST
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(86,2-90,3): check_bind
; @Pulse.Lib.Send.fst(86,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_bind
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_assert
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(86,2-86,20)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(86,2-86,20)
       (Valid
        ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(86,2-86,20)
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(85,12-85,15); use=Pulse.Lib.Send.fst(85,2-85,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_Rewrite
; @Pulse.Lib.Send.fst(85,17-85,54): check_bind
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_Bind
; @Pulse.Lib.Send.fst(85,17-85,54): check_assert
; @Pulse.Lib.Send.fst(85,17-85,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2)))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(85,2-85,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
; Encoding query formula : forall (a: Type)
;   (is: Pulse.Lib.Core.inames)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop))
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(78,26-78,50); use=Pulse.Lib.Send.fst(78,26-78,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,57-79,72); use=Pulse.Lib.Send.fst(79,57-79,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named kinding_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(79,8-79,26); use=Pulse.Lib.Send.fst(79,8-79,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Observable@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9))
; Encoding query formula : forall (a: Type)
;   (is: Pulse.Lib.Core.inames)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop))
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(85,2-85,15): check_return
; @Pulse.Lib.Send.fst(85,2-85,15): Tm_Return
; @Pulse.Lib.Send.fst(85,2-90,3): check_bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_Bind
; @Pulse.Lib.Send.fst(85,2-90,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.atomic_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_b53cd9938651fc8e20f00eab8a7ba3d9 a @x0 @x1 @x2 @x3 @x4)))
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

; QUERY ID: (Pulse.Lib.Send.atomic_impersonate, 11)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)).
;   Pulse.Lib.Core.pure Prims.l_True == Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2)))
      ;; def=Pulse.Lib.Send.fst(106,25-106,44); use=Pulse.Lib.Send.fst(106,25-106,44)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(106,25-106,44); use=Pulse.Lib.Send.fst(106,25-106,44)
       (= (Pulse.Lib.Core.pure Prims.l_True) (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)))))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)).
;   Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre ==
;   Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
       (HasType @x13 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x12 @x2 @x3)))
      ;; def=Pulse.Lib.Send.fst(108,36-108,66); use=Pulse.Lib.Send.fst(108,36-108,66)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(108,36-108,66); use=Pulse.Lib.Send.fst(108,36-108,66)
       (=
        (Pulse.Lib.Core.op_Star_Star
         (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
         (Pulse.Lib.Core.on @x2 @x3))
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)))))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))


; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures post x
(declare-fun Tm_arrow_257b84a9915990df5962d979fb21f952 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_257b84a9915990df5962d979fb21f952
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(109,10-109,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_257b84a9915990df5962d979fb21f952 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_257b84a9915990df5962d979fb21f952 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_257b84a9915990df5962d979fb21f952))
  :named kinding_Tm_arrow_257b84a9915990df5962d979fb21f952))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(109,10-109,33)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_257b84a9915990df5962d979fb21f952 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_257b84a9915990df5962d979fb21f952 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_257b84a9915990df5962d979fb21f952))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_257b84a9915990df5962d979fb21f952))
; interpretation_Tm_arrow_257b84a9915990df5962d979fb21f952
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(109,10-109,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_257b84a9915990df5962d979fb21f952 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(109,10-109,33)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x2 @u1 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_257b84a9915990df5962d979fb21f952.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_257b84a9915990df5962d979fb21f952 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_257b84a9915990df5962d979fb21f952))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_257b84a9915990df5962d979fb21f952))
; __: unit -> _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures post x
(declare-fun Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
  :named kinding_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
; interpretation_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_arrow_257b84a9915990df5962d979fb21f952 @u1 @x2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)) (__: Prims.unit)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures post x)) (x: a) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(111,2-111,3): check_return
; @Pulse.Lib.Send.fst(111,2-111,3): Tm_Return
; @Pulse.Lib.Send.fst(110,2-111,3): check_bind
; @Pulse.Lib.Send.fst(110,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(110,2-111,3): check_bind
; @Pulse.Lib.Send.fst(110,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(108,84-111,3): check_bind
; @Pulse.Lib.Send.fst(108,84-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(108,84-111,3): check_bind
; @Pulse.Lib.Send.fst(108,84-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(108,84-111,3): check_bind
; @Pulse.Lib.Send.fst(108,84-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(108,28-108,83): check_bind
; @Pulse.Lib.Send.fst(108,28-108,83): Tm_Bind
; @Pulse.Lib.Send.fst(108,28-108,83): check_assert
; @Pulse.Lib.Send.fst(108,28-108,83): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(108,2-111,3): check_bind
; @Pulse.Lib.Send.fst(108,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_bind
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_assert
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
       (HasType @x13 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x12 @x2 @x3))
       (HasType @x14 Prims.unit)
       (HasType @x15 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df a @x0 @x1 @x2 @x3 @x4))
       (HasType @x16 @x0)
       (HasType @x17 Prims.unit))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))


; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures post x
(declare-fun Tm_arrow_257b84a9915990df5962d979fb21f952 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_257b84a9915990df5962d979fb21f952
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(109,10-109,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_257b84a9915990df5962d979fb21f952 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_257b84a9915990df5962d979fb21f952 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_257b84a9915990df5962d979fb21f952))
  :named kinding_Tm_arrow_257b84a9915990df5962d979fb21f952))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(109,10-109,33)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_257b84a9915990df5962d979fb21f952 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_257b84a9915990df5962d979fb21f952 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_257b84a9915990df5962d979fb21f952))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_257b84a9915990df5962d979fb21f952))
; interpretation_Tm_arrow_257b84a9915990df5962d979fb21f952
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(109,10-109,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_257b84a9915990df5962d979fb21f952 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Core.fsti(558,6-558,24); use=Pulse.Lib.Send.fst(109,10-109,33)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_25c2722fb7d0796d73767f0e9122061a @x2 @u1 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_257b84a9915990df5962d979fb21f952.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_257b84a9915990df5962d979fb21f952 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_257b84a9915990df5962d979fb21f952))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_257b84a9915990df5962d979fb21f952))
; __: unit -> _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures post x
(declare-fun Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
  :named kinding_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
; interpretation_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_arrow_257b84a9915990df5962d979fb21f952 @u1 @x2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)) (__: Prims.unit)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures post x)) (x: a).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(110,2-110,30): st
; @Pulse.Lib.Send.fst(110,2-110,30): Tm_ST
; @Pulse.Lib.Send.fst(110,2-111,3): check_bind
; @Pulse.Lib.Send.fst(110,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(110,2-111,3): check_bind
; @Pulse.Lib.Send.fst(110,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(108,84-111,3): check_bind
; @Pulse.Lib.Send.fst(108,84-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(108,84-111,3): check_bind
; @Pulse.Lib.Send.fst(108,84-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(108,84-111,3): check_bind
; @Pulse.Lib.Send.fst(108,84-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(108,28-108,83): check_bind
; @Pulse.Lib.Send.fst(108,28-108,83): Tm_Bind
; @Pulse.Lib.Send.fst(108,28-108,83): check_assert
; @Pulse.Lib.Send.fst(108,28-108,83): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(108,2-111,3): check_bind
; @Pulse.Lib.Send.fst(108,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_bind
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_assert
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
       (HasType @x13 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x12 @x2 @x3))
       (HasType @x14 Prims.unit)
       (HasType @x15 (Tm_arrow_12a0f91850cd373bcc1f4e9ba15088df a @x0 @x1 @x2 @x3 @x4))
       (HasType @x16 @x0))
      ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(110,2-110,19)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(110,2-110,19)
       (Valid
        ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(110,2-110,19)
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(108,13-108,26); use=Pulse.Lib.Send.fst(108,2-108,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(108,28-108,83): Tm_Rewrite
; @Pulse.Lib.Send.fst(108,28-108,83): check_bind
; @Pulse.Lib.Send.fst(108,28-108,83): Tm_Bind
; @Pulse.Lib.Send.fst(108,28-108,83): check_assert
; @Pulse.Lib.Send.fst(108,28-108,83): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(108,2-111,3): check_bind
; @Pulse.Lib.Send.fst(108,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_bind
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_assert
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
       (HasType @x13 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x12 @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(108,2-108,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.Send.fst(108,2-111,3): check_bind
; @Pulse.Lib.Send.fst(108,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_bind
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_assert
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(108,2-108,26): check_return
; @Pulse.Lib.Send.fst(108,2-108,26): Tm_Return
; @Pulse.Lib.Send.fst(108,2-111,3): check_bind
; @Pulse.Lib.Send.fst(108,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_bind
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_assert
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(107,2-107,26): st
; @Pulse.Lib.Send.fst(107,2-107,26): Tm_ST
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(107,2-111,3): check_bind
; @Pulse.Lib.Send.fst(107,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_bind
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_assert
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2))
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(107,2-107,20)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(107,2-107,20)
       (Valid
        ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(107,2-107,20)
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(106,12-106,15); use=Pulse.Lib.Send.fst(106,2-106,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (a: Type) (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop)) (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_Rewrite
; @Pulse.Lib.Send.fst(106,17-106,54): check_bind
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_Bind
; @Pulse.Lib.Send.fst(106,17-106,54): check_assert
; @Pulse.Lib.Send.fst(106,17-106,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
       (HasType @x9 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x8 @x2)))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(106,2-106,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
; Encoding query formula : forall (a: Type)
;   (is: Pulse.Lib.Core.inames)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop))
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; x: a -> placeless (post x)
(declare-fun Tm_arrow_650cb7e16a6f658cfca50561717b03c1 (Term Term Universe) Term)
; kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u2))))
    :qid kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named kinding_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x2 @x3 @u4)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
; interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3))
     (and
      ;; def=Pulse.Lib.Send.fst(99,26-99,50); use=Pulse.Lib.Send.fst(99,26-99,50)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Pulse.Lib.Send.placeless (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x1 @x2 @u3)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_650cb7e16a6f658cfca50561717b03c1))

(declare-fun Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 (Term Universe Term Term) Term)
; typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3)
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1))
    :pattern ((Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named typing_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,66-100,81); use=Pulse.Lib.Send.fst(100,66-100,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x3) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
  :named interpretation_Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1))
; _: unit   -> atomic fn        requires loc l ** pre        opens is        returns x : a        ensures loc l ** post x
(declare-fun Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :qid kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named kinding_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Send.fst(100,8-100,26); use=Pulse.Lib.Send.fst(100,8-100,26)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_atomic
           @u1
           @x2
           PulseCore.Observability.Neutral@tok
           @x3
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x4) @x5)
           (Tm_abs_d6ddc9b28ebed4ec965afa9604a74bb1 @x2 @u1 @x4 @x6))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3))
; Encoding query formula : forall (a: Type)
;   (is: Pulse.Lib.Core.inames)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: (_: a -> Pulse.Lib.Core.slprop))
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: (x: a -> Pulse.Lib.Send.placeless (post x)))
;   (f:
;   (_: Prims.unit
;       -> atomic fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            returns x : a
;            ensures Pulse.Lib.Core.loc l ** post x)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(106,2-106,15): check_return
; @Pulse.Lib.Send.fst(106,2-106,15): Tm_Return
; @Pulse.Lib.Send.fst(106,2-111,3): check_bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_Bind
; @Pulse.Lib.Send.fst(106,2-111,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.unobservable_impersonate] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 Pulse.Lib.Core.inames)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 a))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_650cb7e16a6f658cfca50561717b03c1 @x0 @x4 a))
       (HasType @x7 (Tm_arrow_16254fed7bc6f711d0a3198aa3dedcc3 a @x0 @x1 @x2 @x3 @x4)))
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

; QUERY ID: (Pulse.Lib.Send.unobservable_impersonate, 11)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 (Term Term) Term)
; interpretation_Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522
;;; Fact-ids: Name Pulse.Lib.Core.on_elim; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(532,73-532,83); use=Pulse.Lib.Core.fsti(532,73-532,83)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x1) @x2))
    :pattern ((ApplyTT (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522))
  :named interpretation_Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522))
; typing_Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522
;;; Fact-ids: Name Pulse.Lib.Core.on_elim; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(532,73-532,83); use=Pulse.Lib.Core.fsti(532,73-532,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x0 @x1))
    :qid typing_Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522))
  :named typing_Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522))
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)).
;   Pulse.Lib.Core.pure Prims.l_True == Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1)))
      ;; def=Pulse.Lib.Send.fst(122,25-122,44); use=Pulse.Lib.Send.fst(122,25-122,44)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(122,25-122,44); use=Pulse.Lib.Send.fst(122,25-122,44)
       (= (Pulse.Lib.Core.pure Prims.l_True) (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.loc @x1)))))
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.placeless pre) (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)).
;   Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre ==
;   Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x1 @x2))
       (HasType @x12 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x11 @x1 @x2)))
      ;; def=Pulse.Lib.Send.fst(124,36-124,66); use=Pulse.Lib.Send.fst(124,36-124,66)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(124,36-124,66); use=Pulse.Lib.Send.fst(124,36-124,66)
       (=
        (Pulse.Lib.Core.op_Star_Star
         (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.loc @x1))
         (Pulse.Lib.Core.on @x1 @x2))
        (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x1) @x2)))))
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_abs_9529a96e97d1e8aeea35a053a245280b (Term) Term)
; interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(563,19-563,23); use=Pulse.Lib.Core.fsti(564,46-564,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x1) @x0) @x1)
    :pattern ((ApplyTT (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x1) @x0))
    :qid interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b))
  :named interpretation_Tm_abs_9529a96e97d1e8aeea35a053a245280b))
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
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures post
(declare-fun Tm_arrow_872a291051e9bbcd0b0243f021628b2f (Term Term Term Term) Term)
; kinding_Tm_arrow_872a291051e9bbcd0b0243f021628b2f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(564,6-564,23); use=Pulse.Lib.Send.fst(125,2-125,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_872a291051e9bbcd0b0243f021628b2f @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_872a291051e9bbcd0b0243f021628b2f @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_872a291051e9bbcd0b0243f021628b2f))
  :named kinding_Tm_arrow_872a291051e9bbcd0b0243f021628b2f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(564,6-564,23); use=Pulse.Lib.Send.fst(125,2-125,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_872a291051e9bbcd0b0243f021628b2f @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_872a291051e9bbcd0b0243f021628b2f @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_872a291051e9bbcd0b0243f021628b2f))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_872a291051e9bbcd0b0243f021628b2f))
; interpretation_Tm_arrow_872a291051e9bbcd0b0243f021628b2f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(564,6-564,23); use=Pulse.Lib.Send.fst(125,2-125,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_872a291051e9bbcd0b0243f021628b2f @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Core.fsti(564,6-564,23); use=Pulse.Lib.Send.fst(125,2-125,24)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_9529a96e97d1e8aeea35a053a245280b @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_872a291051e9bbcd0b0243f021628b2f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_872a291051e9bbcd0b0243f021628b2f @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_872a291051e9bbcd0b0243f021628b2f))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_872a291051e9bbcd0b0243f021628b2f))
; __: unit -> _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures post
(declare-fun Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57 (Term Term Term Term) Term)
; kinding_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57))
  :named kinding_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57))
; interpretation_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57 @x1 @x2 @x3 @x4))
     (and
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_872a291051e9bbcd0b0243f021628b2f @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.placeless pre) (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)) (__: Prims.unit)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures post)) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(126,2-126,26): st
; @Pulse.Lib.Send.fst(126,2-126,26): Tm_ST
; @Pulse.Lib.Send.fst(126,2-126,26): Tm_Return
; @Pulse.Lib.Send.fst(125,2-126,27): check_bind
; @Pulse.Lib.Send.fst(125,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(125,2-125,64): check_bind
; @Pulse.Lib.Send.fst(125,2-125,64): Tm_Bind
; @Pulse.Lib.Send.fst(125,2-126,27): check_bind
; @Pulse.Lib.Send.fst(125,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(124,28-124,83): check_bind
; @Pulse.Lib.Send.fst(124,28-124,83): Tm_Bind
; @Pulse.Lib.Send.fst(124,28-124,83): check_assert
; @Pulse.Lib.Send.fst(124,28-124,83): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(124,2-126,27): check_bind
; @Pulse.Lib.Send.fst(124,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_bind
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_assert
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(122,2-126,27): check_bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x1 @x2))
       (HasType @x12 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x11 @x1 @x2))
       (HasType @x13 Prims.unit)
       (HasType @x14 (Tm_arrow_f5eb74a8da12ca27433e8f65ac6f2b57 @x0 @x1 @x2 @x3))
       (HasType @x15 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(126,2-126,19)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(126,2-126,19)
       (Valid
        ;; def=Pulse.Lib.Send.fst(39,9-39,26); use=Pulse.Lib.Send.fst(126,2-126,19)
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
(declare-fun Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_kinding_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 (Pulse.Lib.Core.loc @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named refinement_interpretation_Tm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; haseq for Tm_refine_565e44c35e70c45423f5a4ade3b2eae3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(124,13-124,26); use=Pulse.Lib.Send.fst(124,2-124,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x0 @x1 @x2))))
    :qid haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
  :named haseqTm_refine_565e44c35e70c45423f5a4ade3b2eae3))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.placeless pre) (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l (Pulse.Lib.Core.loc l) pre)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(124,28-124,83): Tm_Rewrite
; @Pulse.Lib.Send.fst(124,28-124,83): check_bind
; @Pulse.Lib.Send.fst(124,28-124,83): Tm_Bind
; @Pulse.Lib.Send.fst(124,28-124,83): check_assert
; @Pulse.Lib.Send.fst(124,28-124,83): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(124,2-126,27): check_bind
; @Pulse.Lib.Send.fst(124,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_bind
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_assert
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(122,2-126,27): check_bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x1 @x2))
       (HasType @x12 (Tm_refine_565e44c35e70c45423f5a4ade3b2eae3 @x11 @x1 @x2)))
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
(declare-fun Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_kinding_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3))
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2))
        (Pulse.Lib.Core.on @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named refinement_interpretation_Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; haseq for Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(540,30-540,65); use=Pulse.Lib.Send.fst(124,2-124,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x0 @x1))))
    :qid haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
  :named haseqTm_refine_ca5f3d1446e35568d45d5fc4a0a13895))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.placeless pre) (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l ** pre) ==
;       Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) ** Pulse.Lib.Core.on l pre)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.Send.fst(124,2-126,27): check_bind
; @Pulse.Lib.Send.fst(124,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_bind
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_assert
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(122,2-126,27): check_bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_ca5f3d1446e35568d45d5fc4a0a13895 @x1 @x2)))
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.placeless pre) (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(124,2-124,26): check_return
; @Pulse.Lib.Send.fst(124,2-124,26): Tm_Return
; @Pulse.Lib.Send.fst(124,2-126,27): check_bind
; @Pulse.Lib.Send.fst(124,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_bind
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_assert
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(122,2-126,27): check_bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit))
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames) (l: Pulse.Lib.Loc.loc_id) (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.placeless pre) (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(123,2-123,26): st
; @Pulse.Lib.Send.fst(123,2-123,26): Tm_ST
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(123,2-126,27): check_bind
; @Pulse.Lib.Send.fst(123,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_bind
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_assert
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(122,2-126,27): check_bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(123,2-123,20)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(123,2-123,20)
       (Valid
        ;; def=Pulse.Lib.Send.fst(30,9-30,27); use=Pulse.Lib.Send.fst(123,2-123,20)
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
(declare-fun Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_kinding_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
      (= @x2 (Pulse.Lib.Core.on_loc_eq @x3 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named refinement_interpretation_Tm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; haseq for Tm_refine_2c7c9c65d8d8420e315728e00ac2d063
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(122,12-122,15); use=Pulse.Lib.Send.fst(122,2-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x0 @x1))))
    :qid haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
  :named haseqTm_refine_2c7c9c65d8d8420e315728e00ac2d063))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_loc_eq l l)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_Rewrite
; @Pulse.Lib.Send.fst(122,17-122,54): check_bind
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_Bind
; @Pulse.Lib.Send.fst(122,17-122,54): check_assert
; @Pulse.Lib.Send.fst(122,17-122,54): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(122,2-126,27): check_bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1))
       (HasType @x8 (Tm_refine_2c7c9c65d8d8420e315728e00ac2d063 @x7 @x1)))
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
(declare-fun Tm_refine_af2740727f8818f840ebc61720563d5c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af2740727f8818f840ebc61720563d5c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_kinding_Tm_refine_af2740727f8818f840ebc61720563d5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.loc @x2)) (Pulse.Lib.Core.pure Prims.l_True))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af2740727f8818f840ebc61720563d5c @x2)))
    :qid refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
  :named refinement_interpretation_Tm_refine_af2740727f8818f840ebc61720563d5c))
; haseq for Tm_refine_af2740727f8818f840ebc61720563d5c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(542,29-542,64); use=Pulse.Lib.Send.fst(122,2-122,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af2740727f8818f840ebc61720563d5c @x0))))
    :qid haseqTm_refine_af2740727f8818f840ebc61720563d5c))
  :named haseqTm_refine_af2740727f8818f840ebc61720563d5c))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l (Pulse.Lib.Core.loc l) == Pulse.Lib.Core.pure Prims.l_True)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.Send.fst(122,2-126,27): check_bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_af2740727f8818f840ebc61720563d5c @x1)))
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l ** pre        opens is        ensures loc l ** post
(declare-fun Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 (Term Term Term Term) Term)
; kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named kinding_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x2 @x3 @x4 @x5)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Send.fst(117,8-117,25); use=Pulse.Lib.Send.fst(117,8-117,25)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           @x1
           (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.loc @x2) @x3)
           (Tm_abs_f5f8ce1cd00c4d84837b7d87e2149522 @x2 @x4))))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x1 @x2 @x3 @x4)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_9c4d6ab60e7664b0cc719f271d845716))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (l: Pulse.Lib.Loc.loc_id)
;   (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.placeless pre)
;   (_: Pulse.Lib.Send.placeless post)
;   (f:
;   (_: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** pre
;            opens is
;            ensures Pulse.Lib.Core.loc l ** post)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Send.fst(122,2-122,15): check_return
; @Pulse.Lib.Send.fst(122,2-122,15): Tm_Return
; @Pulse.Lib.Send.fst(122,2-126,27): check_bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_Bind
; @Pulse.Lib.Send.fst(122,2-126,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.ghost_impersonate] (...)’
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
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.placeless @x2))
       (HasType @x5 (Pulse.Lib.Send.placeless @x3))
       (HasType @x6 (Tm_arrow_9c4d6ab60e7664b0cc719f271d845716 @x0 @x1 @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.Send.ghost_impersonate, 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))

(declare-fun Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(138,13-138,19); use=Pulse.Lib.Send.fst(138,2-138,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
  :named refinement_kinding_Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(138,13-138,19); use=Pulse.Lib.Send.fst(138,2-138,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(138,13-138,19); use=Pulse.Lib.Send.fst(138,2-138,19)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
  :named refinement_interpretation_Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
; haseq for Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(138,13-138,19); use=Pulse.Lib.Send.fst(138,2-138,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
  :named haseqTm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
; Encoding query formula : forall (a: Pulse.Lib.Core.slprop)
;   (b: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.placeless a)
;   (_: Pulse.Lib.Send.placeless b)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l1 (a ** b) == Pulse.Lib.Core.on l1 a ** Pulse.Lib.Core.on l1 b))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l1 a b)).
;   Pulse.Lib.Core.on l1 (a ** b) == Pulse.Lib.Core.on l1 a ** Pulse.Lib.Core.on l1 b
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_star] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 (Pulse.Lib.Send.placeless @x0))
       (HasType @x3 (Pulse.Lib.Send.placeless @x1))
       (HasType @x4 Pulse.Lib.Loc.loc_id)
       (HasType @x5 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x4))
       (HasType @x6 (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x4 @x0 @x1))
       (HasType @x7 (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x6 @x4 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(138,29-138,65); use=Pulse.Lib.Send.fst(138,29-138,65)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(138,29-138,65); use=Pulse.Lib.Send.fst(138,29-138,65)
       (=
        (Pulse.Lib.Core.on @x4 (Pulse.Lib.Core.op_Star_Star @x0 @x1))
        (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.on @x4 @x0) (Pulse.Lib.Core.on @x4 @x1)))))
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

; QUERY ID: (Pulse.Lib.Send.placeless_star, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))

(declare-fun Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(138,13-138,19); use=Pulse.Lib.Send.fst(138,2-138,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
  :named refinement_kinding_Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(138,13-138,19); use=Pulse.Lib.Send.fst(138,2-138,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(138,13-138,19); use=Pulse.Lib.Send.fst(138,2-138,19)
      (= @x2 (Pulse.Lib.Core.on_star_eq @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
  :named refinement_interpretation_Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
; haseq for Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(138,13-138,19); use=Pulse.Lib.Send.fst(138,2-138,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))
  :named haseqTm_refine_af4ca49d1f7ce67bdeed1207d1bf614a))


; Encoding query formula : forall (a: Pulse.Lib.Core.slprop) (b: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.placeless a)
;   (_: Pulse.Lib.Send.placeless b) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l1 (a ** b) == Pulse.Lib.Core.on l1 a ** Pulse.Lib.Core.on l1 b))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l1 a b)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l2 (a ** b) == Pulse.Lib.Core.on l2 a ** Pulse.Lib.Core.on l2 b))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_star_eq l2 a b)).
;   Pulse.Lib.Core.on l2 a ** Pulse.Lib.Core.on l2 b == Pulse.Lib.Core.on l2 (a ** b)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_star] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 (Pulse.Lib.Send.placeless @x0))
       (HasType @x3 (Pulse.Lib.Send.placeless @x1))
       (HasType @x4 Pulse.Lib.Loc.loc_id)
       (HasType @x5 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x4))
       (HasType @x6 (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x4 @x0 @x1))
       (HasType @x7 (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x6 @x4 @x0 @x1))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_b6687f548680b6dcb6ea777d854f4e37 @x5 @x0 @x1))
       (HasType @x12 (Tm_refine_af4ca49d1f7ce67bdeed1207d1bf614a @x11 @x5 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(141,29-141,53); use=Pulse.Lib.Send.fst(141,29-141,53)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(141,29-141,53); use=Pulse.Lib.Send.fst(141,29-141,53)
       (=
        (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.on @x5 @x0) (Pulse.Lib.Core.on @x5 @x1))
        (Pulse.Lib.Core.on @x5 (Pulse.Lib.Core.op_Star_Star @x0 @x1)))))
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

; QUERY ID: (Pulse.Lib.Send.placeless_star, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; Encoding query formula : forall (p: Prims.prop)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.unit)
;   (__: Prims.squash p)
;   (__: Prims.unit)
;   (_: Prims.unit).
;   p
; Context: While encoding a query
; @Pulse.Lib.Send.fst(148,6-148,23): st
; @Pulse.Lib.Send.fst(148,6-148,23): Tm_ST
; @Pulse.Lib.Send.fst(148,6-148,23): Tm_Return
; @Pulse.Lib.Send.fst(148,6-148,23): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(147,4-149,5): check_bind
; @Pulse.Lib.Send.fst(147,4-149,5): Tm_Bind
; @Pulse.Lib.Send.fst(146,4-149,5): check_bind
; @Pulse.Lib.Send.fst(146,4-149,5): Tm_Bind
; @Pulse.Lib.Send.fst(146,4-149,5): check_bind
; @Pulse.Lib.Send.fst(146,4-149,5): Tm_Bind
; @Pulse.Lib.Send.fst(146,4-149,5): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(145,2-150,3): check_bind
; @Pulse.Lib.Send.fst(145,2-150,3): Tm_Bind
; @Pulse.Lib.Send.fst(145,2-150,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_pure] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (Prims.squash @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(148,21-148,22); use=Pulse.Lib.Send.fst(148,21-148,22)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(148,21-148,22); use=Pulse.Lib.Send.fst(148,21-148,22)
       (Valid
        ;; def=Pulse.Lib.Send.fst(148,21-148,22); use=Pulse.Lib.Send.fst(148,21-148,22)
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

; QUERY ID: (Pulse.Lib.Send.placeless_pure, 1)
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


; Encoding query formula : forall (l1: Pulse.Lib.Loc.loc_id)
;   (l2: Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (l1 == l2))
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.squash (l1 == l2)).
;   Pulse.Lib.Core.loc l1 == Pulse.Lib.Core.loc l2
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.on_loc_intro] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(173,12-173,28); use=Pulse.Lib.Send.fst(173,12-173,28)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(173,12-173,28); use=Pulse.Lib.Send.fst(173,12-173,28)
       (= (Pulse.Lib.Core.loc @x0) (Pulse.Lib.Core.loc @x1))))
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

; QUERY ID: (Pulse.Lib.Send.on_loc_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0 (Term Term) Term)
; typing_Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,59-78,72); use=Pulse.Lib.Send.fst(172,2-172,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0 @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0 @x0 @x1))
    :qid typing_Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0))
  :named typing_Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0))
; interpretation_Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,59-78,72); use=Pulse.Lib.Send.fst(172,2-172,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0 @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.loc @x1)
      (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.loc @x2))))
    :pattern ((ApplyTT (Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0))
  :named interpretation_Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0))
; _: unit   -> ghost fn        requires loc l1 ** pure (l1 == l2)        ensures loc l1 ** on l1 (loc l2)
(declare-fun Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b (Term Term) Term)
; kinding_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Send.fst(172,2-172,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b))
  :named kinding_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Send.fst(172,2-172,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b @x2 @x3)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b))
; interpretation_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Send.fst(172,2-172,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b @x1 @x2))
     (and
      ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Send.fst(172,2-172,19)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Core.loc @x1)
            (Pulse.Lib.Core.pure (Prims.eq2 U_zero Pulse.Lib.Loc.loc_id @x1 @x2)))
           (Tm_abs_d79c08ee23f51bc56ce6dca4f8ecfce0 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b @x1 @x2)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b))
; __: unit -> _: unit   -> ghost fn        requires loc l1 ** pure (l1 == l2)        ensures loc l1 ** on l1 (loc l2)
(declare-fun Tm_arrow_594648c3b537a9c856d38254f912f1a7 (Term Term) Term)
; kinding_Tm_arrow_594648c3b537a9c856d38254f912f1a7
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_594648c3b537a9c856d38254f912f1a7 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_594648c3b537a9c856d38254f912f1a7 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_594648c3b537a9c856d38254f912f1a7))
  :named kinding_Tm_arrow_594648c3b537a9c856d38254f912f1a7))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_594648c3b537a9c856d38254f912f1a7 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_594648c3b537a9c856d38254f912f1a7 @x2 @x3)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_594648c3b537a9c856d38254f912f1a7))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_594648c3b537a9c856d38254f912f1a7))
; interpretation_Tm_arrow_594648c3b537a9c856d38254f912f1a7
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_594648c3b537a9c856d38254f912f1a7 @x1 @x2))
     (and
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_be0ee7b93f65d65fe371a88d9aaa4d3b @x1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_594648c3b537a9c856d38254f912f1a7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_594648c3b537a9c856d38254f912f1a7 @x1 @x2)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_594648c3b537a9c856d38254f912f1a7))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_594648c3b537a9c856d38254f912f1a7))
; Encoding query formula : forall (l1: Pulse.Lib.Loc.loc_id)
;   (l2: Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (l1 == l2))
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l1 ** Pulse.Lib.Core.pure (l1 == l2)
;            ensures Pulse.Lib.Core.loc l1 ** Pulse.Lib.Core.on l1 (Pulse.Lib.Core.loc l2))).
;   l1 == l2
; Context: While encoding a query
; @Pulse.Lib.Send.fst(172,2-175,3): st
; @Pulse.Lib.Send.fst(172,2-175,3): Tm_ST
; @Pulse.Lib.Send.fst(172,2-175,3): check_bind
; @Pulse.Lib.Send.fst(172,2-175,3): Tm_Bind
; @Pulse.Lib.Send.fst(172,2-175,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.on_loc_intro] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))
       (HasType @x3 (Tm_arrow_594648c3b537a9c856d38254f912f1a7 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(168,30-172,38); use=Pulse.Lib.Send.fst(172,30-172,38)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(168,30-172,38); use=Pulse.Lib.Send.fst(172,30-172,38)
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

; QUERY ID: (Pulse.Lib.Send.on_loc_intro, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l1: Pulse.Lib.Loc.loc_id)
;   (l2: Pulse.Lib.Loc.loc_id)
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (__: Prims.squash (l1 == l2)).
;   l1 == l2
; Context: While encoding a query
; @Pulse.Lib.Send.fst(185,4-185,21): st
; @Pulse.Lib.Send.fst(185,4-185,21): Tm_ST
; @Pulse.Lib.Send.fst(185,4-185,21): Tm_Return
; @Pulse.Lib.Send.fst(184,4-185,22): check_bind
; @Pulse.Lib.Send.fst(184,4-185,22): Tm_Bind
; @Pulse.Lib.Send.fst(184,4-185,22): check_bind
; @Pulse.Lib.Send.fst(184,4-185,22): Tm_Bind
; @Pulse.Lib.Send.fst(184,4-185,22): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(183,2-186,3): check_bind
; @Pulse.Lib.Send.fst(183,2-186,3): Tm_Bind
; @Pulse.Lib.Send.fst(183,2-186,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.on_loc_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(183,47-183,55); use=Pulse.Lib.Send.fst(183,2-183,55)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(183,47-183,55); use=Pulse.Lib.Send.fst(183,2-183,55)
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

; QUERY ID: (Pulse.Lib.Send.on_loc_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309 (Term Term) Term)
; interpretation_Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309
;;; Fact-ids: Name Pulse.Lib.Core.loc_gather; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(528,77-528,100); use=Pulse.Lib.Core.fsti(528,77-528,100)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309 @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.loc @x1)
      (Pulse.Lib.Core.pure (Prims.eq2 U_zero Pulse.Lib.Loc.loc_id @x1 @x2))))
    :pattern ((ApplyTT (Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309))
  :named interpretation_Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309))
; typing_Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309
;;; Fact-ids: Name Pulse.Lib.Core.loc_gather; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(528,77-528,100); use=Pulse.Lib.Core.fsti(528,77-528,100)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309 @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309 @x0 @x1))
    :qid typing_Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309))
  :named typing_Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309))
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> ghost fn        requires loc l1 ** on l1 (loc l2)        ensures loc l1 ** pure (l1 == l2)
(declare-fun Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6 (Term Term) Term)
; kinding_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Send.fst(183,2-183,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6))
  :named kinding_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Send.fst(183,2-183,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6 @x2 @x3)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6))
; interpretation_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Send.fst(183,2-183,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6 @x1 @x2))
     (and
      ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.Send.fst(183,2-183,19)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Core.loc @x1)
            (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.loc @x2)))
           (Tm_abs_dbe054c1da3fb82d2f4edfa36fa04309 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6 @x1 @x2)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6))
; __: unit -> _: unit   -> ghost fn        requires loc l1 ** on l1 (loc l2)        ensures loc l1 ** pure (l1 == l2)
(declare-fun Tm_arrow_1cf822a396bd890f93492f96687df1c8 (Term Term) Term)
; kinding_Tm_arrow_1cf822a396bd890f93492f96687df1c8
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_1cf822a396bd890f93492f96687df1c8 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_1cf822a396bd890f93492f96687df1c8 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_1cf822a396bd890f93492f96687df1c8))
  :named kinding_Tm_arrow_1cf822a396bd890f93492f96687df1c8))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1cf822a396bd890f93492f96687df1c8 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1cf822a396bd890f93492f96687df1c8 @x2 @x3)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_1cf822a396bd890f93492f96687df1c8))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_1cf822a396bd890f93492f96687df1c8))
; interpretation_Tm_arrow_1cf822a396bd890f93492f96687df1c8
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1cf822a396bd890f93492f96687df1c8 @x1 @x2))
     (and
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_b11c3a8dea39b6e285ba6f29be02c1b6 @x1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_1cf822a396bd890f93492f96687df1c8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1cf822a396bd890f93492f96687df1c8 @x1 @x2)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_1cf822a396bd890f93492f96687df1c8))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_1cf822a396bd890f93492f96687df1c8))

; Encoding query formula : forall (l1: Pulse.Lib.Loc.loc_id)
;   (l2: Pulse.Lib.Loc.loc_id)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l1 ** Pulse.Lib.Core.on l1 (Pulse.Lib.Core.loc l2)
;            ensures Pulse.Lib.Core.loc l1 ** Pulse.Lib.Core.pure (l1 == l2)))
;   (_fret: Prims.unit)
;   (__: Prims.squash (l1 == l2)).
;   l1 == l2
; Context: While encoding a query
; @Pulse.Lib.Send.fst(183,2-186,3): st
; @Pulse.Lib.Send.fst(183,2-186,3): Tm_ST
; @Pulse.Lib.Send.fst(183,2-186,3): check_bind
; @Pulse.Lib.Send.fst(183,2-186,3): Tm_Bind
; @Pulse.Lib.Send.fst(183,2-186,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.on_loc_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_arrow_1cf822a396bd890f93492f96687df1c8 @x0 @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(181,16-181,24); use=Pulse.Lib.Send.fst(181,16-181,24)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(181,16-181,24); use=Pulse.Lib.Send.fst(181,16-181,24)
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

; QUERY ID: (Pulse.Lib.Send.on_loc_elim, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_28815775b5ae92fe1df5bd60843c01b2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(194,11-194,18); use=Pulse.Lib.Send.fst(194,2-194,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named refinement_kinding_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(194,11-194,18); use=Pulse.Lib.Send.fst(194,2-194,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(194,11-194,18); use=Pulse.Lib.Send.fst(194,2-194,18)
      (= @x2 (Pulse.Lib.Core.on_on_eq @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named refinement_interpretation_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
; haseq for Tm_refine_28815775b5ae92fe1df5bd60843c01b2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(194,11-194,18); use=Pulse.Lib.Send.fst(194,2-194,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named haseqTm_refine_28815775b5ae92fe1df5bd60843c01b2))
; Encoding query formula : forall (l1: Pulse.Lib.Loc.loc_id)
;   (l2: Pulse.Lib.Loc.loc_id)
;   (p: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (Pulse.Lib.Core.on l1 (Pulse.Lib.Core.on l2 p) == Pulse.Lib.Core.on l2 p))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_on_eq l1 l2 p)).
;   Pulse.Lib.Core.on l2 p == Pulse.Lib.Core.on l1 (Pulse.Lib.Core.on l2 p)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.on_on_intro] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x0 @x1 @x2))
       (HasType @x4 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x3 @x0 @x1 @x2)))
      ;; def=Pulse.Lib.Send.fst(195,10-195,23); use=Pulse.Lib.Send.fst(195,10-195,23)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(195,10-195,23); use=Pulse.Lib.Send.fst(195,10-195,23)
       (= (Pulse.Lib.Core.on @x1 @x2) (Pulse.Lib.Core.on @x0 (Pulse.Lib.Core.on @x1 @x2)))))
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

; QUERY ID: (Pulse.Lib.Send.on_on_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_28815775b5ae92fe1df5bd60843c01b2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(203,11-203,18); use=Pulse.Lib.Send.fst(203,2-203,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named refinement_kinding_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(203,11-203,18); use=Pulse.Lib.Send.fst(203,2-203,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(203,11-203,18); use=Pulse.Lib.Send.fst(203,2-203,18)
      (= @x2 (Pulse.Lib.Core.on_on_eq @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named refinement_interpretation_Tm_refine_28815775b5ae92fe1df5bd60843c01b2))
; haseq for Tm_refine_28815775b5ae92fe1df5bd60843c01b2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(203,11-203,18); use=Pulse.Lib.Send.fst(203,2-203,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_28815775b5ae92fe1df5bd60843c01b2))
  :named haseqTm_refine_28815775b5ae92fe1df5bd60843c01b2))
; Encoding query formula : forall (l1: Pulse.Lib.Loc.loc_id)
;   (l2: Pulse.Lib.Loc.loc_id)
;   (p: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (Pulse.Lib.Core.on l1 (Pulse.Lib.Core.on l2 p) == Pulse.Lib.Core.on l2 p))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_on_eq l1 l2 p)).
;   Pulse.Lib.Core.on l1 (Pulse.Lib.Core.on l2 p) == Pulse.Lib.Core.on l2 p
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.on_on_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_c31ef87338cbfc23094e9372c304f7b5 @x0 @x1 @x2))
       (HasType @x4 (Tm_refine_28815775b5ae92fe1df5bd60843c01b2 @x3 @x0 @x1 @x2)))
      ;; def=Pulse.Lib.Send.fst(204,10-204,31); use=Pulse.Lib.Send.fst(204,10-204,31)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(204,10-204,31); use=Pulse.Lib.Send.fst(204,10-204,31)
       (= (Pulse.Lib.Core.on @x0 (Pulse.Lib.Core.on @x1 @x2)) (Pulse.Lib.Core.on @x1 @x2))))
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

; QUERY ID: (Pulse.Lib.Send.on_on_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id) (p: Prims.prop) (__: Prims.squash p). p
; Context: While encoding a query
; @Pulse.Lib.Send.fst(212,2-212,31): st
; @Pulse.Lib.Send.fst(212,2-212,31): Tm_ST
; @Pulse.Lib.Send.fst(212,2-212,31): Tm_Return
; @Pulse.Lib.Send.fst(212,2-212,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.on_pure_intro] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Prims.squash @x1)))
      ;; def=Pulse.Lib.Send.fst(212,27-212,28); use=Pulse.Lib.Send.fst(212,27-212,28)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(212,27-212,28); use=Pulse.Lib.Send.fst(212,27-212,28)
       (Valid
        ;; def=Pulse.Lib.Send.fst(212,27-212,28); use=Pulse.Lib.Send.fst(212,27-212,28)
        @x1)))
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

; QUERY ID: (Pulse.Lib.Send.on_pure_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id) (p: Prims.prop) (_fret: Prims.unit) (__: Prims.squash p). p
; Context: While encoding a query
; @Pulse.Lib.Send.fst(220,2-220,30): st
; @Pulse.Lib.Send.fst(220,2-220,30): Tm_ST
; @Pulse.Lib.Send.fst(220,2-220,30): Tm_Return
; @Pulse.Lib.Send.fst(220,2-220,30): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.on_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 Prims.unit)
       (HasType @x3 (Prims.squash @x1)))
      ;; def=Pulse.Lib.Send.fst(218,15-218,16); use=Pulse.Lib.Send.fst(218,15-218,16)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(218,15-218,16); use=Pulse.Lib.Send.fst(218,15-218,16)
       (Valid
        ;; def=Pulse.Lib.Send.fst(218,15-218,16); use=Pulse.Lib.Send.fst(218,15-218,16)
        @x1)))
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

; QUERY ID: (Pulse.Lib.Send.on_pure_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Pulse.Lib.Core.later_credit (Term) Term)
(declare-fun Pulse.Lib.Core.on_later_credit_eq (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_b893d553b27334ec4770469f5ff4d81f (Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_b893d553b27334ec4770469f5ff4d81f
;;; Fact-ids: Name Pulse.Lib.Core.on_later_credit_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(573,36-573,77); use=Pulse.Lib.Core.fsti(573,36-573,77)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x0 @x1))))
    :qid haseqTm_refine_b893d553b27334ec4770469f5ff4d81f))
  :named haseqTm_refine_b893d553b27334ec4770469f5ff4d81f))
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
; Lemma: Pulse.Lib.Core.timeless_later_credit
;;; Fact-ids: Name Pulse.Lib.Core.timeless_later_credit; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     ;; def=Pulse.Lib.Core.fsti(576,8-576,37); use=Pulse.Lib.Core.fsti(576,8-576,37)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(576,8-576,37); use=Pulse.Lib.Core.fsti(576,8-576,37)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.later_credit @x0))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.later_credit @x0)))
    :qid lemma_Pulse.Lib.Core.timeless_later_credit))
  :named lemma_Pulse.Lib.Core.timeless_later_credit))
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
;;; Fact-ids: Name Pulse.Lib.Core.on_later_credit_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(573,36-573,77); use=Pulse.Lib.Core.fsti(573,36-573,77)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(573,36-573,77); use=Pulse.Lib.Core.fsti(573,36-573,77)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.later_credit @x3)) (Pulse.Lib.Core.later_credit @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b893d553b27334ec4770469f5ff4d81f))
  :named refinement_interpretation_Tm_refine_b893d553b27334ec4770469f5ff4d81f))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.on_later_credit_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(573,36-573,77); use=Pulse.Lib.Core.fsti(573,36-573,77)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b893d553b27334ec4770469f5ff4d81f))
  :named refinement_kinding_Tm_refine_b893d553b27334ec4770469f5ff4d81f))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.later_credit; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(571,4-571,16); use=Pulse.Lib.Core.fsti(571,4-571,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (Pulse.Lib.Core.later_credit @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.later_credit @x0))
    :qid typing_Pulse.Lib.Core.later_credit))
  :named typing_Pulse.Lib.Core.later_credit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on_later_credit_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(573,4-573,22); use=Pulse.Lib.Core.fsti(573,4-573,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 Prims.nat))
     (HasType
      (Pulse.Lib.Core.on_later_credit_eq @x0 @x1)
      (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x0 @x1)))
    :pattern ((Pulse.Lib.Core.on_later_credit_eq @x0 @x1))
    :qid typing_Pulse.Lib.Core.on_later_credit_eq))
  :named typing_Pulse.Lib.Core.on_later_credit_eq))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))

(declare-fun Tm_refine_f29ba47d79dce14c851b24f143d291df (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(250,21-250,27); use=Pulse.Lib.Send.fst(250,2-250,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f29ba47d79dce14c851b24f143d291df @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f29ba47d79dce14c851b24f143d291df @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f29ba47d79dce14c851b24f143d291df))
  :named refinement_kinding_Tm_refine_f29ba47d79dce14c851b24f143d291df))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(250,21-250,27); use=Pulse.Lib.Send.fst(250,2-250,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f29ba47d79dce14c851b24f143d291df @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(250,21-250,27); use=Pulse.Lib.Send.fst(250,2-250,27)
      (= @x2 (Pulse.Lib.Core.on_later_credit_eq @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f29ba47d79dce14c851b24f143d291df @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f29ba47d79dce14c851b24f143d291df))
  :named refinement_interpretation_Tm_refine_f29ba47d79dce14c851b24f143d291df))
; haseq for Tm_refine_f29ba47d79dce14c851b24f143d291df
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(250,21-250,27); use=Pulse.Lib.Send.fst(250,2-250,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f29ba47d79dce14c851b24f143d291df @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f29ba47d79dce14c851b24f143d291df @x0 @x1 @x2))))
    :qid haseqTm_refine_f29ba47d79dce14c851b24f143d291df))
  :named haseqTm_refine_f29ba47d79dce14c851b24f143d291df))


; Encoding query formula : forall (amt: Prims.nat)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l1 (Pulse.Lib.Core.later_credit amt) ==
;       Pulse.Lib.Core.later_credit amt))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_later_credit_eq l1 amt))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l2 (Pulse.Lib.Core.later_credit amt) ==
;       Pulse.Lib.Core.later_credit amt))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_later_credit_eq l2 amt)).
;   Pulse.Lib.Core.on l1 (Pulse.Lib.Core.later_credit amt) ==
;   Pulse.Lib.Core.on l2 (Pulse.Lib.Core.later_credit amt)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_later_credit] (...)’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x1))
       (HasType @x3 (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x1 @x0))
       (HasType @x4 (Tm_refine_f29ba47d79dce14c851b24f143d291df @x3 @x1 @x0))
       (HasType @x5 (Tm_refine_b893d553b27334ec4770469f5ff4d81f @x2 @x0))
       (HasType @x6 (Tm_refine_f29ba47d79dce14c851b24f143d291df @x5 @x2 @x0)))
      ;; def=Pulse.Lib.Send.fst(252,10-252,40); use=Pulse.Lib.Send.fst(252,10-252,40)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(252,10-252,40); use=Pulse.Lib.Send.fst(252,10-252,40)
       (=
        (Pulse.Lib.Core.on @x1 (Pulse.Lib.Core.later_credit @x0))
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.later_credit @x0)))))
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

; QUERY ID: (Pulse.Lib.Send.placeless_later_credit, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.equiv (Term Term) Term)
(declare-fun Pulse.Lib.Core.on_equiv_eq (Term Term Term) Term)
(declare-fun Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb (Term Term Term) Term)
; haseq for Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb
;;; Fact-ids: Name Pulse.Lib.Core.on_equiv_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(608,31-608,62); use=Pulse.Lib.Core.fsti(608,31-608,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x0 @x1 @x2))))
    :qid haseqTm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb))
  :named haseqTm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.on_equiv_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(608,31-608,62); use=Pulse.Lib.Core.fsti(608,31-608,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(608,31-608,62); use=Pulse.Lib.Core.fsti(608,31-608,62)
      (= (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.equiv @x3 @x4)) (Pulse.Lib.Core.equiv @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb))
  :named refinement_interpretation_Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.on_equiv_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(608,31-608,62); use=Pulse.Lib.Core.fsti(608,31-608,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb))
  :named refinement_kinding_Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(606,4-606,9); use=Pulse.Lib.Core.fsti(606,4-606,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.equiv @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.equiv @x0 @x1))
    :qid typing_Pulse.Lib.Core.equiv))
  :named typing_Pulse.Lib.Core.equiv))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on_equiv_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(608,4-608,15); use=Pulse.Lib.Core.fsti(608,4-608,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Core.on_equiv_eq @x0 @x1 @x2)
      (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Core.on_equiv_eq @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Core.on_equiv_eq))
  :named typing_Pulse.Lib.Core.on_equiv_eq))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))

(declare-fun Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(256,14-256,20); use=Pulse.Lib.Send.fst(256,2-256,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b))
  :named refinement_kinding_Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(256,14-256,20); use=Pulse.Lib.Send.fst(256,2-256,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(256,14-256,20); use=Pulse.Lib.Send.fst(256,2-256,20)
      (= @x2 (Pulse.Lib.Core.on_equiv_eq @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b))
  :named refinement_interpretation_Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b))
; haseq for Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(256,14-256,20); use=Pulse.Lib.Send.fst(256,2-256,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b))
  :named haseqTm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b))


; Encoding query formula : forall (a: Pulse.Lib.Core.slprop)
;   (b: Pulse.Lib.Core.slprop)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__: Prims.squash (Pulse.Lib.Core.on l1 (Pulse.Lib.Core.equiv a b) == Pulse.Lib.Core.equiv a b))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_equiv_eq l1 a b))
;   (__: Prims.squash (Pulse.Lib.Core.on l2 (Pulse.Lib.Core.equiv a b) == Pulse.Lib.Core.equiv a b))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_equiv_eq l2 a b)).
;   Pulse.Lib.Core.on l1 (Pulse.Lib.Core.equiv a b) == Pulse.Lib.Core.on l2 (Pulse.Lib.Core.equiv a b)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_equiv] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
       (HasType @x4 (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x2 @x0 @x1))
       (HasType @x5 (Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b @x4 @x2 @x0 @x1))
       (HasType @x6 (Tm_refine_8d8e0afe73f0275bffeb9ec6eadbbedb @x3 @x0 @x1))
       (HasType @x7 (Tm_refine_4adf1b0d6a60ebe7689bfd9ae6b8e83b @x6 @x3 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(258,10-258,33); use=Pulse.Lib.Send.fst(258,10-258,33)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(258,10-258,33); use=Pulse.Lib.Send.fst(258,10-258,33)
       (=
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.equiv @x0 @x1))
        (Pulse.Lib.Core.on @x3 (Pulse.Lib.Core.equiv @x0 @x1)))))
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

; QUERY ID: (Pulse.Lib.Send.placeless_equiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.on_slprop_ref_pts_to_eq (Term Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop_ref () Term)
(declare-fun Pulse.Lib.Core.slprop_ref_pts_to (Term Term) Term)
(declare-fun Tm_refine_a1899d6ab1d46761192c27ef5119f7cc (Term Term Term) Term)
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop_ref; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop_ref (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.slprop_ref))
; haseq for Tm_refine_a1899d6ab1d46761192c27ef5119f7cc
;;; Fact-ids: Name Pulse.Lib.Core.on_slprop_ref_pts_to_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(634,43-634,98); use=Pulse.Lib.Core.fsti(634,43-634,98)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x0 @x1 @x2))))
    :qid haseqTm_refine_a1899d6ab1d46761192c27ef5119f7cc))
  :named haseqTm_refine_a1899d6ab1d46761192c27ef5119f7cc))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.on_slprop_ref_pts_to_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(634,43-634,98); use=Pulse.Lib.Core.fsti(634,43-634,98)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(634,43-634,98); use=Pulse.Lib.Core.fsti(634,43-634,98)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.slprop_ref_pts_to @x3 @x4))
       (Pulse.Lib.Core.slprop_ref_pts_to @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a1899d6ab1d46761192c27ef5119f7cc))
  :named refinement_interpretation_Tm_refine_a1899d6ab1d46761192c27ef5119f7cc))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.on_slprop_ref_pts_to_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(634,43-634,98); use=Pulse.Lib.Core.fsti(634,43-634,98)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1899d6ab1d46761192c27ef5119f7cc))
  :named refinement_kinding_Tm_refine_a1899d6ab1d46761192c27ef5119f7cc))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on_slprop_ref_pts_to_eq; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(634,4-634,27); use=Pulse.Lib.Core.fsti(634,4-634,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Core.slprop_ref)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Core.on_slprop_ref_pts_to_eq @x0 @x1 @x2)
      (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Core.on_slprop_ref_pts_to_eq @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Core.on_slprop_ref_pts_to_eq))
  :named typing_Pulse.Lib.Core.on_slprop_ref_pts_to_eq))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop_ref; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop_ref (Tm_type U_zero)) :named typing_Pulse.Lib.Core.slprop_ref))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))

(declare-fun Tm_refine_993b96fe5af084dce2065fd5957e0194 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(262,26-262,32); use=Pulse.Lib.Send.fst(262,2-262,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_993b96fe5af084dce2065fd5957e0194 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_993b96fe5af084dce2065fd5957e0194 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_993b96fe5af084dce2065fd5957e0194))
  :named refinement_kinding_Tm_refine_993b96fe5af084dce2065fd5957e0194))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(262,26-262,32); use=Pulse.Lib.Send.fst(262,2-262,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_993b96fe5af084dce2065fd5957e0194 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(262,26-262,32); use=Pulse.Lib.Send.fst(262,2-262,32)
      (= @x2 (Pulse.Lib.Core.on_slprop_ref_pts_to_eq @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_993b96fe5af084dce2065fd5957e0194 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_993b96fe5af084dce2065fd5957e0194))
  :named refinement_interpretation_Tm_refine_993b96fe5af084dce2065fd5957e0194))
; haseq for Tm_refine_993b96fe5af084dce2065fd5957e0194
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(262,26-262,32); use=Pulse.Lib.Send.fst(262,2-262,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_993b96fe5af084dce2065fd5957e0194 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_993b96fe5af084dce2065fd5957e0194 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_993b96fe5af084dce2065fd5957e0194))
  :named haseqTm_refine_993b96fe5af084dce2065fd5957e0194))


; Encoding query formula : forall (x: Pulse.Lib.Core.slprop_ref)
;   (y: Pulse.Lib.Core.slprop)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l1 (Pulse.Lib.Core.slprop_ref_pts_to x y) ==
;       Pulse.Lib.Core.slprop_ref_pts_to x y))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_slprop_ref_pts_to_eq l1 x y))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l2 (Pulse.Lib.Core.slprop_ref_pts_to x y) ==
;       Pulse.Lib.Core.slprop_ref_pts_to x y))
;   (__: Prims.squash (__ == Pulse.Lib.Core.on_slprop_ref_pts_to_eq l2 x y)).
;   Pulse.Lib.Core.on l1 (Pulse.Lib.Core.slprop_ref_pts_to x y) ==
;   Pulse.Lib.Core.on l2 (Pulse.Lib.Core.slprop_ref_pts_to x y)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.placeless_slprop_ref_pts_to] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop_ref)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
       (HasType @x4 (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x2 @x0 @x1))
       (HasType @x5 (Tm_refine_993b96fe5af084dce2065fd5957e0194 @x4 @x2 @x0 @x1))
       (HasType @x6 (Tm_refine_a1899d6ab1d46761192c27ef5119f7cc @x3 @x0 @x1))
       (HasType @x7 (Tm_refine_993b96fe5af084dce2065fd5957e0194 @x6 @x3 @x0 @x1)))
      ;; def=Pulse.Lib.Send.fst(264,10-264,45); use=Pulse.Lib.Send.fst(264,10-264,45)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(264,10-264,45); use=Pulse.Lib.Send.fst(264,10-264,45)
       (=
        (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.slprop_ref_pts_to @x0 @x1))
        (Pulse.Lib.Core.on @x3 (Pulse.Lib.Core.slprop_ref_pts_to @x0 @x1)))))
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

; QUERY ID: (Pulse.Lib.Send.placeless_slprop_ref_pts_to, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Loc.process_of (Term) Term)
; l: Pulse.Lib.Loc.loc_id -> slprop
(declare-fun Tm_arrow_23a195642641a8d79304790543c7b830 () Term)
; interpretation_Tm_arrow_23a195642641a8d79304790543c7b830
;;; Fact-ids: Name Pulse.Lib.Core.loc_get; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(460,15-526,33); use=Pulse.Lib.Core.fsti(526,17-526,26)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_23a195642641a8d79304790543c7b830)
     (and
      ;; def=Pulse.Lib.Core.fsti(460,15-526,33); use=Pulse.Lib.Core.fsti(526,17-526,26)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Loc.loc_id)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_23a195642641a8d79304790543c7b830.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_23a195642641a8d79304790543c7b830))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_23a195642641a8d79304790543c7b830))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_23a195642641a8d79304790543c7b830))
; kinding_Tm_arrow_23a195642641a8d79304790543c7b830
;;; Fact-ids: Name Pulse.Lib.Core.loc_get; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_23a195642641a8d79304790543c7b830
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_23a195642641a8d79304790543c7b830))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_75eb05a635790394b710ed0b0d300f5d (Term) Term)
; typing_Tm_abs_75eb05a635790394b710ed0b0d300f5d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(165,53-165,97); use=Pulse.Lib.Send.fsti(165,53-165,97)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x0)
     Tm_arrow_23a195642641a8d79304790543c7b830)
    :pattern ((Tm_abs_75eb05a635790394b710ed0b0d300f5d @x0))
    :qid typing_Tm_abs_75eb05a635790394b710ed0b0d300f5d))
  :named typing_Tm_abs_75eb05a635790394b710ed0b0d300f5d))
; interpretation_Tm_abs_75eb05a635790394b710ed0b0d300f5d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(165,53-165,97); use=Pulse.Lib.Send.fsti(165,53-165,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.loc @x0)
      (Pulse.Lib.Core.pure
       (Prims.eq2
        U_zero
        Pulse.Lib.Loc.loc_id
        (Pulse.Lib.Loc.process_of @x0)
        (Pulse.Lib.Loc.process_of @x1)))))
    :pattern ((ApplyTT (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x1) @x0))
    :qid interpretation_Tm_abs_75eb05a635790394b710ed0b0d300f5d))
  :named interpretation_Tm_abs_75eb05a635790394b710ed0b0d300f5d))
; Encoding query formula : forall (p: Pulse.Lib.Loc.loc_id).
;   (* - Could not prove post-condition *)
;   Pulse.Lib.Core.timeless (exists* (l: Pulse.Lib.Loc.loc_id).
;         Pulse.Lib.Core.loc l **
;         Pulse.Lib.Core.pure (Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of p))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let in_same_process’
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
      ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Send.fsti(165,42-165,97)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Send.fsti(165,42-165,97)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Send.fsti(165,42-165,97)
        (Pulse.Lib.Core.timeless
         (Pulse.Lib.Core.op_exists_Star
          U_zero
          Pulse.Lib.Loc.loc_id
          (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x0))))))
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

; QUERY ID: (Pulse.Lib.Send.in_same_process, 1)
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
(declare-fun Tm_refine_c996cf62602f095fd3c99d481e0480d2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(301,25-301,26); use=Pulse.Lib.Send.fst(301,25-301,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(301,25-301,26); use=Pulse.Lib.Send.fst(301,25-301,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(301,25-301,26); use=Pulse.Lib.Send.fst(301,25-301,26)
      (=
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
       (Pulse.Lib.Loc.process_of @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; haseq for Tm_refine_c996cf62602f095fd3c99d481e0480d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(301,25-301,26); use=Pulse.Lib.Send.fst(301,25-301,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1))))
    :qid haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
; Encoding query formula : forall (p: Pulse.Lib.Loc.loc_id)
;   (_: Prims.unit)
;   (_l2: FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of _l2 == Pulse.Lib.Loc.process_of p)).
;   Pulse.Lib.Loc.process_of _l2 == Pulse.Lib.Loc.process_of p
; Context: While encoding a query
; @Pulse.Lib.Send.fst(303,2-303,24): check_assert
; @Pulse.Lib.Send.fst(303,2-303,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(302,2-302,24): check_assert
; @Pulse.Lib.Send.fst(302,2-302,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(301,2-301,26): check_assert
; @Pulse.Lib.Send.fst(301,2-301,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(301,2-303,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.dup_in_same_process] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.unit)
       (HasType @x2 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x3 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x0)))
      ;; def=Pulse.Lib.Send.fst(303,23-303,24); use=Pulse.Lib.Send.fst(303,23-303,24)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(303,23-303,24); use=Pulse.Lib.Send.fst(303,23-303,24)
       (=
        (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
        (Pulse.Lib.Loc.process_of @x0))))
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

; QUERY ID: (Pulse.Lib.Send.dup_in_same_process, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c996cf62602f095fd3c99d481e0480d2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(301,25-301,26); use=Pulse.Lib.Send.fst(301,25-301,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(301,25-301,26); use=Pulse.Lib.Send.fst(301,25-301,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(301,25-301,26); use=Pulse.Lib.Send.fst(301,25-301,26)
      (=
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
       (Pulse.Lib.Loc.process_of @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; haseq for Tm_refine_c996cf62602f095fd3c99d481e0480d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(301,25-301,26); use=Pulse.Lib.Send.fst(301,25-301,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1))))
    :qid haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
; Encoding query formula : forall (p: Pulse.Lib.Loc.loc_id)
;   (_: Prims.unit)
;   (_l2: FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of _l2 == Pulse.Lib.Loc.process_of p)).
;   Pulse.Lib.Loc.process_of _l2 == Pulse.Lib.Loc.process_of p
; Context: While encoding a query
; @Pulse.Lib.Send.fst(302,2-302,24): check_assert
; @Pulse.Lib.Send.fst(302,2-302,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(301,2-301,26): check_assert
; @Pulse.Lib.Send.fst(301,2-301,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(301,2-303,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.dup_in_same_process] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.unit)
       (HasType @x2 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x3 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x0)))
      ;; def=Pulse.Lib.Send.fst(302,23-302,24); use=Pulse.Lib.Send.fst(302,23-302,24)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(302,23-302,24); use=Pulse.Lib.Send.fst(302,23-302,24)
       (=
        (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
        (Pulse.Lib.Loc.process_of @x0))))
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

; QUERY ID: (Pulse.Lib.Send.dup_in_same_process, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_ba9dc63952db87f65b8b0a6b9438273e (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(309,46-311,28); use=Pulse.Lib.Send.fst(309,46-311,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ba9dc63952db87f65b8b0a6b9438273e @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ba9dc63952db87f65b8b0a6b9438273e @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ba9dc63952db87f65b8b0a6b9438273e))
  :named refinement_kinding_Tm_refine_ba9dc63952db87f65b8b0a6b9438273e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(309,46-311,28); use=Pulse.Lib.Send.fst(309,46-311,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ba9dc63952db87f65b8b0a6b9438273e @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(309,46-311,28); use=Pulse.Lib.Send.fst(309,46-311,28)
      (= (ApplyTT @x2 @x3) (ApplyTT @x2 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ba9dc63952db87f65b8b0a6b9438273e @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ba9dc63952db87f65b8b0a6b9438273e))
  :named refinement_interpretation_Tm_refine_ba9dc63952db87f65b8b0a6b9438273e))
; haseq for Tm_refine_ba9dc63952db87f65b8b0a6b9438273e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(309,46-311,28); use=Pulse.Lib.Send.fst(309,46-311,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ba9dc63952db87f65b8b0a6b9438273e @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ba9dc63952db87f65b8b0a6b9438273e @x0 @x1 @x2))))
    :qid haseqTm_refine_ba9dc63952db87f65b8b0a6b9438273e))
  :named haseqTm_refine_ba9dc63952db87f65b8b0a6b9438273e))
; Encoding query formula : forall (b: Type0)
;   (g: (_: Pulse.Lib.Loc.loc_id -> b))
;   (p: Pulse.Lib.Core.slprop)
;   (inst: Pulse.Lib.Send.is_send_across g p)
;   (l: Pulse.Lib.Loc.loc_id)
;   (l': Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (g l == g l')).
;   g l == g l'
; Context: While encoding a query
; @Pulse.Lib.Send.fst(314,2-314,6): core_check_term_at_type
; @Pulse.Lib.Send.fst(314,2-314,11): st
; @Pulse.Lib.Send.fst(314,2-314,11): Tm_ST
; @Pulse.Lib.Send.fst(314,2-314,11): Tm_Return
; @Pulse.Lib.Send.fst(314,2-314,11): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_across_elim] (...)’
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
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
       (HasType @x4 Pulse.Lib.Loc.loc_id)
       (HasType @x5 Pulse.Lib.Loc.loc_id)
       (HasType @x6 (Tm_refine_ba9dc63952db87f65b8b0a6b9438273e @x1 @x4 @x5)))
      ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
       (= (ApplyTT @x1 @x4) (ApplyTT @x1 @x5))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_across_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Loc.process_of@tok () Term)
(declare-fun Pulse.Lib.Send.is_send (Term) Term)
; _: loc_id -> loc_id
(declare-fun Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62 () Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Send.is_send; Namespace Pulse.Lib.Send
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Loc.process_of@tok))
  :named @kick_partial_app_b3742536a795040da18ba7fd36b7390d))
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
; kinding_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62 (Tm_type U_zero))
  :named kinding_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Loc.process_of@tok @x0) (Pulse.Lib.Loc.process_of @x0))
    :pattern ((ApplyTT Pulse.Lib.Loc.process_of@tok @x0))
    :qid token_correspondence_Pulse.Lib.Loc.process_of))
  :named token_correspondence_Pulse.Lib.Loc.process_of))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ff54d9ae52ec4424970453ed69c681f0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(319,28-319,46); use=Pulse.Lib.Send.fst(319,17-319,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ff54d9ae52ec4424970453ed69c681f0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ff54d9ae52ec4424970453ed69c681f0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ff54d9ae52ec4424970453ed69c681f0))
  :named refinement_kinding_Tm_refine_ff54d9ae52ec4424970453ed69c681f0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(319,28-319,46); use=Pulse.Lib.Send.fst(319,17-319,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ff54d9ae52ec4424970453ed69c681f0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(319,28-319,46); use=Pulse.Lib.Send.fst(319,17-319,46)
      (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ff54d9ae52ec4424970453ed69c681f0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ff54d9ae52ec4424970453ed69c681f0))
  :named refinement_interpretation_Tm_refine_ff54d9ae52ec4424970453ed69c681f0))
; haseq for Tm_refine_ff54d9ae52ec4424970453ed69c681f0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(319,28-319,46); use=Pulse.Lib.Send.fst(319,17-319,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ff54d9ae52ec4424970453ed69c681f0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ff54d9ae52ec4424970453ed69c681f0 @x0 @x1))))
    :qid haseqTm_refine_ff54d9ae52ec4424970453ed69c681f0))
  :named haseqTm_refine_ff54d9ae52ec4424970453ed69c681f0))
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (inst: Pulse.Lib.Send.is_send p)
;   (l: Pulse.Lib.Loc.loc_id)
;   (l': Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l')).
;   Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l'
; Context: While encoding a query
; @Pulse.Lib.Send.fst(322,2-322,43): st
; @Pulse.Lib.Send.fst(322,2-322,43): Tm_ST
; @Pulse.Lib.Send.fst(322,2-322,43): Tm_Return
; @Pulse.Lib.Send.fst(322,2-322,43): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_elim] (...)’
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
       (HasType @x1 (Pulse.Lib.Send.is_send @x0))
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 Pulse.Lib.Loc.loc_id)
       (HasType @x4 (Tm_refine_ff54d9ae52ec4424970453ed69c681f0 @x2 @x3)))
      ;; def=Pulse.Lib.Send.fst(322,2-322,43); use=Pulse.Lib.Send.fst(322,2-322,43)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(322,2-322,43); use=Pulse.Lib.Send.fst(322,2-322,43)
       (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of @x3))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c996cf62602f095fd3c99d481e0480d2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(330,25-330,26); use=Pulse.Lib.Send.fst(330,25-330,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(330,25-330,26); use=Pulse.Lib.Send.fst(330,25-330,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(330,25-330,26); use=Pulse.Lib.Send.fst(330,25-330,26)
      (=
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
       (Pulse.Lib.Loc.process_of @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; haseq for Tm_refine_c996cf62602f095fd3c99d481e0480d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(330,25-330,26); use=Pulse.Lib.Send.fst(330,25-330,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1))))
    :qid haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.is_send p)
;   (l: Pulse.Lib.Loc.loc_id)
;   (_l3: FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of _l3 == Pulse.Lib.Loc.process_of l)).
;   Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of _l3
; Context: While encoding a query
; @Pulse.Lib.Send.fst(332,2-332,19): st
; @Pulse.Lib.Send.fst(332,2-332,19): Tm_ST
; @Pulse.Lib.Send.fst(332,2-334,25): check_bind
; @Pulse.Lib.Send.fst(332,2-334,25): Tm_Bind
; @Pulse.Lib.Send.fst(332,2-334,25): check_bind
; @Pulse.Lib.Send.fst(332,2-334,25): Tm_Bind
; @Pulse.Lib.Send.fst(331,2-331,24): check_assert
; @Pulse.Lib.Send.fst(331,2-331,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(330,2-330,26): check_assert
; @Pulse.Lib.Send.fst(330,2-330,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(330,2-334,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_elim_on] (...)’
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
       (HasType @x1 (Pulse.Lib.Send.is_send @x0))
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x4 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x3 @x2)))
      (or
       label_1
       (=
        (Pulse.Lib.Loc.process_of @x2)
        (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x3)))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_elim_on, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c996cf62602f095fd3c99d481e0480d2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(330,25-330,26); use=Pulse.Lib.Send.fst(330,25-330,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(330,25-330,26); use=Pulse.Lib.Send.fst(330,25-330,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(330,25-330,26); use=Pulse.Lib.Send.fst(330,25-330,26)
      (=
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
       (Pulse.Lib.Loc.process_of @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; haseq for Tm_refine_c996cf62602f095fd3c99d481e0480d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(330,25-330,26); use=Pulse.Lib.Send.fst(330,25-330,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1))))
    :qid haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.is_send p)
;   (l: Pulse.Lib.Loc.loc_id)
;   (_l3: FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of _l3 == Pulse.Lib.Loc.process_of l))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Loc.process_of _l3 == Pulse.Lib.Loc.process_of l
; Context: While encoding a query
; @Pulse.Lib.Send.fst(334,2-334,24): check_assert
; @Pulse.Lib.Send.fst(334,2-334,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(333,2-334,25): check_bind
; @Pulse.Lib.Send.fst(333,2-334,25): Tm_Bind
; @Pulse.Lib.Send.fst(333,2-334,25): check_bind
; @Pulse.Lib.Send.fst(333,2-334,25): Tm_Bind
; @Pulse.Lib.Send.fst(332,2-334,25): check_bind
; @Pulse.Lib.Send.fst(332,2-334,25): Tm_Bind
; @Pulse.Lib.Send.fst(332,2-334,25): check_bind
; @Pulse.Lib.Send.fst(332,2-334,25): Tm_Bind
; @Pulse.Lib.Send.fst(331,2-331,24): check_assert
; @Pulse.Lib.Send.fst(331,2-331,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(330,2-330,26): check_assert
; @Pulse.Lib.Send.fst(330,2-330,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(330,2-334,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_elim_on] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 (Pulse.Lib.Send.is_send @x0))
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x4 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x3 @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(334,23-334,24); use=Pulse.Lib.Send.fst(334,23-334,24)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(334,23-334,24); use=Pulse.Lib.Send.fst(334,23-334,24)
       (=
        (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x3))
        (Pulse.Lib.Loc.process_of @x2))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_elim_on, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c996cf62602f095fd3c99d481e0480d2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(342,25-342,26); use=Pulse.Lib.Send.fst(342,25-342,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(342,25-342,26); use=Pulse.Lib.Send.fst(342,25-342,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(342,25-342,26); use=Pulse.Lib.Send.fst(342,25-342,26)
      (=
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
       (Pulse.Lib.Loc.process_of @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; haseq for Tm_refine_c996cf62602f095fd3c99d481e0480d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(342,25-342,26); use=Pulse.Lib.Send.fst(342,25-342,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1))))
    :qid haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.is_send p)
;   (l: Pulse.Lib.Loc.loc_id)
;   (_l3: FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of _l3 == Pulse.Lib.Loc.process_of l))
;   (__: Prims.unit).
;   Pulse.Lib.Loc.process_of _l3 == Pulse.Lib.Loc.process_of l
; Context: While encoding a query
; @Pulse.Lib.Send.fst(345,2-345,18): st
; @Pulse.Lib.Send.fst(345,2-345,18): Tm_ST
; @Pulse.Lib.Send.fst(345,2-346,25): check_bind
; @Pulse.Lib.Send.fst(345,2-346,25): Tm_Bind
; @Pulse.Lib.Send.fst(345,2-346,25): check_bind
; @Pulse.Lib.Send.fst(345,2-346,25): Tm_Bind
; @Pulse.Lib.Send.fst(344,2-346,25): check_bind
; @Pulse.Lib.Send.fst(344,2-346,25): Tm_Bind
; @Pulse.Lib.Send.fst(344,2-346,25): check_bind
; @Pulse.Lib.Send.fst(344,2-346,25): Tm_Bind
; @Pulse.Lib.Send.fst(343,2-343,24): check_assert
; @Pulse.Lib.Send.fst(343,2-343,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(342,2-342,26): check_assert
; @Pulse.Lib.Send.fst(342,2-342,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(342,2-346,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_intro_on] (...)’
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
       (HasType @x1 (Pulse.Lib.Send.is_send @x0))
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x4 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x3 @x2))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(345,2-345,18); use=Pulse.Lib.Send.fst(345,2-345,18)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(345,2-345,18); use=Pulse.Lib.Send.fst(345,2-345,18)
       (=
        (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x3))
        (Pulse.Lib.Loc.process_of @x2))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_intro_on, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c996cf62602f095fd3c99d481e0480d2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(342,25-342,26); use=Pulse.Lib.Send.fst(342,25-342,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(342,25-342,26); use=Pulse.Lib.Send.fst(342,25-342,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(342,25-342,26); use=Pulse.Lib.Send.fst(342,25-342,26)
      (=
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
       (Pulse.Lib.Loc.process_of @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; haseq for Tm_refine_c996cf62602f095fd3c99d481e0480d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(342,25-342,26); use=Pulse.Lib.Send.fst(342,25-342,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1))))
    :qid haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.is_send p)
;   (l: Pulse.Lib.Loc.loc_id)
;   (_l3: FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of _l3 == Pulse.Lib.Loc.process_of l))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Loc.process_of _l3 == Pulse.Lib.Loc.process_of l
; Context: While encoding a query
; @Pulse.Lib.Send.fst(346,2-346,24): check_assert
; @Pulse.Lib.Send.fst(346,2-346,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(345,2-346,25): check_bind
; @Pulse.Lib.Send.fst(345,2-346,25): Tm_Bind
; @Pulse.Lib.Send.fst(345,2-346,25): check_bind
; @Pulse.Lib.Send.fst(345,2-346,25): Tm_Bind
; @Pulse.Lib.Send.fst(344,2-346,25): check_bind
; @Pulse.Lib.Send.fst(344,2-346,25): Tm_Bind
; @Pulse.Lib.Send.fst(344,2-346,25): check_bind
; @Pulse.Lib.Send.fst(344,2-346,25): Tm_Bind
; @Pulse.Lib.Send.fst(343,2-343,24): check_assert
; @Pulse.Lib.Send.fst(343,2-343,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(342,2-342,26): check_assert
; @Pulse.Lib.Send.fst(342,2-342,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(342,2-346,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_intro_on] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 (Pulse.Lib.Send.is_send @x0))
       (HasType @x2 Pulse.Lib.Loc.loc_id)
       (HasType @x3 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x4 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x3 @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(346,23-346,24); use=Pulse.Lib.Send.fst(346,23-346,24)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(346,23-346,24); use=Pulse.Lib.Send.fst(346,23-346,24)
       (=
        (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x3))
        (Pulse.Lib.Loc.process_of @x2))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_intro_on, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.is_send p) (l: Pulse.Lib.Loc.loc_id).
;   Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of (Pulse.Lib.Loc.process_of l)
; Context: While encoding a query
; @Pulse.Lib.Send.fst(354,2-354,37): check_assert
; @Pulse.Lib.Send.fst(354,2-354,37): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(354,2-355,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_elim_on'] (...)’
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
       (HasType @x1 (Pulse.Lib.Send.is_send @x0))
       (HasType @x2 Pulse.Lib.Loc.loc_id))
      ;; def=Pulse.Lib.Send.fst(354,35-354,36); use=Pulse.Lib.Send.fst(354,24-354,36)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(354,35-354,36); use=Pulse.Lib.Send.fst(354,24-354,36)
       (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of (Pulse.Lib.Loc.process_of @x2)))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_elim_on', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop) (_: Pulse.Lib.Send.is_send p) (l: Pulse.Lib.Loc.loc_id).
;   Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of (Pulse.Lib.Loc.process_of l)
; Context: While encoding a query
; @Pulse.Lib.Send.fst(363,2-363,37): check_assert
; @Pulse.Lib.Send.fst(363,2-363,37): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(363,2-364,36): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_intro_on'] (...)’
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
       (HasType @x1 (Pulse.Lib.Send.is_send @x0))
       (HasType @x2 Pulse.Lib.Loc.loc_id))
      ;; def=Pulse.Lib.Send.fst(363,35-363,36); use=Pulse.Lib.Send.fst(363,24-363,36)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(363,35-363,36); use=Pulse.Lib.Send.fst(363,24-363,36)
       (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of (Pulse.Lib.Loc.process_of @x2)))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_intro_on', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Type0)
;   (g: (_: Pulse.Lib.Loc.loc_id -> b))
;   (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.is_send_across g p)
;   (_: Pulse.Lib.Send.is_send_across g q)
;   (l: Pulse.Lib.Loc.loc_id)
;   (l': Pulse.Lib.Loc.loc_id{g l == g l'}).
;   g l == g l'
; Context: While encoding a query
; @Pulse.Lib.Send.fst(372,2-372,28): st
; @Pulse.Lib.Send.fst(372,2-372,28): Tm_ST
; @Pulse.Lib.Send.fst(372,2-373,29): check_bind
; @Pulse.Lib.Send.fst(372,2-373,29): Tm_Bind
; @Pulse.Lib.Send.fst(372,2-373,29): check_bind
; @Pulse.Lib.Send.fst(372,2-373,29): Tm_Bind
; @Pulse.Lib.Send.fst(372,2-373,29): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_across_star] (...)’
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
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 Pulse.Lib.Loc.loc_id)
       (HasType @x7 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x6)))
      ;; def=Pulse.Lib.Send.fsti(173,17-173,28); use=Pulse.Lib.Send.fst(371,58-372,21)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fsti(173,17-173,28); use=Pulse.Lib.Send.fst(371,58-372,21)
       (= (ApplyTT @x1 @x6) (ApplyTT @x1 @x7))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_across_star, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (b: Type0)
;   (g: (_: Pulse.Lib.Loc.loc_id -> b))
;   (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.is_send_across g p)
;   (_: Pulse.Lib.Send.is_send_across g q)
;   (l: Pulse.Lib.Loc.loc_id)
;   (l': Pulse.Lib.Loc.loc_id{g l == g l'})
;   (__: Prims.unit).
;   g l == g l'
; Context: While encoding a query
; @Pulse.Lib.Send.fst(373,2-373,28): st
; @Pulse.Lib.Send.fst(373,2-373,28): Tm_ST
; @Pulse.Lib.Send.fst(373,2-373,28): Tm_Return
; @Pulse.Lib.Send.fst(372,2-373,29): check_bind
; @Pulse.Lib.Send.fst(372,2-373,29): Tm_Bind
; @Pulse.Lib.Send.fst(372,2-373,29): check_bind
; @Pulse.Lib.Send.fst(372,2-373,29): Tm_Bind
; @Pulse.Lib.Send.fst(372,2-373,29): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_across_star] (...)’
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
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 (Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 Pulse.Lib.Loc.loc_id)
       (HasType @x7 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x6))
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.Send.fsti(173,17-173,28); use=Pulse.Lib.Send.fst(371,58-373,21)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fsti(173,17-173,28); use=Pulse.Lib.Send.fst(371,58-373,21)
       (= (ApplyTT @x1 @x6) (ApplyTT @x1 @x7))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_across_star, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)


; x: a -> is_send_across g (p x)
(declare-fun Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba (Term Term Term Term Universe) Term)
; kinding_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(376,79-376,99); use=Pulse.Lib.Send.fst(376,79-376,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType
     (Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba @x0 @x1 @x2 @x3 @u4)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba @x0 @x1 @x2 @x3 @u4)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u4))))
    :qid kinding_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba))
  :named kinding_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(376,79-376,99); use=Pulse.Lib.Send.fst(376,79-376,99)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba @x2 @x3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba @x2 @x3 @x4 @x5 @u6)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba))
; interpretation_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(376,79-376,99); use=Pulse.Lib.Send.fst(376,79-376,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba @x1 @x2 @x3 @x4 @u5))
     (and
      ;; def=Pulse.Lib.Send.fst(376,79-376,99); use=Pulse.Lib.Send.fst(376,79-376,99)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType (ApplyTT @x0 @x6) (Pulse.Lib.Send.is_send_across @x2 @x3 (ApplyTT @x4 @x6))))
        :pattern ((ApplyTT @x0 @x6))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba @x1 @x2 @x3 @x4 @u5)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba))

; Encoding query formula : forall (b: Type0) (g: (_: Pulse.Lib.Loc.loc_id -> b)) (a: Type) (p: (_: a -> Pulse.Lib.Core.slprop))
;   (_: (x: a -> Pulse.Lib.Send.is_send_across g (p x))) (l: Pulse.Lib.Loc.loc_id)
;   (l': Pulse.Lib.Loc.loc_id{g l == g l'}) (_x7: FStar.Ghost.erased a) (__: Prims.unit)
;   (_: Prims.unit) (_x10: FStar.Ghost.erased a).
;   g l == g l'
; Context: While encoding a query
; @Pulse.Lib.Send.fst(380,4-380,34): st
; @Pulse.Lib.Send.fst(380,4-380,34): Tm_ST
; @Pulse.Lib.Send.fst(380,4-380,34): Tm_Return
; @Pulse.Lib.Send.fst(379,4-379,29): check_assert
; @Pulse.Lib.Send.fst(379,4-379,29): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(379,4-380,35): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(378,2-381,3): check_bind
; @Pulse.Lib.Send.fst(378,2-381,3): Tm_Bind
; @Pulse.Lib.Send.fst(378,2-381,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_across_exists'] (...)’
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
       (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
       (HasType @x2 (Tm_type a))
       (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x2 a))
       (HasType @x4 (Tm_arrow_e2b8226ae2766d8ae5db0d57af46c2ba @x2 @x0 @x1 @x3 a))
       (HasType @x5 Pulse.Lib.Loc.loc_id)
       (HasType @x6 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x5))
       (HasType @x7 (FStar.Ghost.erased a @x2))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 (FStar.Ghost.erased a @x2)))
      ;; def=Pulse.Lib.Send.fsti(173,17-173,28); use=Pulse.Lib.Send.fst(376,101-380,23)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fsti(173,17-173,28); use=Pulse.Lib.Send.fst(376,101-380,23)
       (= (ApplyTT @x1 @x5) (ApplyTT @x1 @x6))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_across_exists', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9c506cf0c3c802ea432a612dbb14622d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2)))
    :qid refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; haseq for Tm_refine_9c506cf0c3c802ea432a612dbb14622d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0))))
    :qid haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))
(declare-fun Tm_refine_c996cf62602f095fd3c99d481e0480d2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(391,29-391,40); use=Pulse.Lib.Send.fst(391,29-391,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_kinding_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(391,29-391,40); use=Pulse.Lib.Send.fst(391,29-391,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Send.fst(391,29-391,40); use=Pulse.Lib.Send.fst(391,29-391,40)
      (=
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
       (Pulse.Lib.Loc.process_of @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named refinement_interpretation_Tm_refine_c996cf62602f095fd3c99d481e0480d2))
; haseq for Tm_refine_c996cf62602f095fd3c99d481e0480d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(391,29-391,40); use=Pulse.Lib.Send.fst(391,29-391,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x0 @x1))))
    :qid haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
  :named haseqTm_refine_c996cf62602f095fd3c99d481e0480d2))
(declare-fun Tm_refine_256c5bdeb129a98f56fb762306c5efb6 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_256c5bdeb129a98f56fb762306c5efb6))
  :named refinement_kinding_Tm_refine_256c5bdeb129a98f56fb762306c5efb6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (= @x2 (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_256c5bdeb129a98f56fb762306c5efb6))
  :named refinement_interpretation_Tm_refine_256c5bdeb129a98f56fb762306c5efb6))
; haseq for Tm_refine_256c5bdeb129a98f56fb762306c5efb6
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x0 @x1))))
    :qid haseqTm_refine_256c5bdeb129a98f56fb762306c5efb6))
  :named haseqTm_refine_256c5bdeb129a98f56fb762306c5efb6))
; Encoding query formula : forall (p: Pulse.Lib.Loc.loc_id) (l: Pulse.Lib.Loc.loc_id)
;   (l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l'})
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (l'': FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of l'' == Pulse.Lib.Loc.process_of p)) (__: Prims.unit)
;   (__: Prims.squash (l == l'')) (__: Prims.unit) (_: Prims.unit).
;   Pulse.Lib.Loc.process_of l' == Pulse.Lib.Loc.process_of p
; Context: While encoding a query
; @Pulse.Lib.Send.fst(394,8-394,30): check_assert
; @Pulse.Lib.Send.fst(394,8-394,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(394,8-395,37): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(393,6-396,7): check_bind
; @Pulse.Lib.Send.fst(393,6-396,7): Tm_Bind
; @Pulse.Lib.Send.fst(392,6-396,7): check_bind
; @Pulse.Lib.Send.fst(392,6-396,7): Tm_Bind
; @Pulse.Lib.Send.fst(392,6-396,7): check_bind
; @Pulse.Lib.Send.fst(392,6-396,7): Tm_Bind
; @Pulse.Lib.Send.fst(391,32-391,43): check_assert
; @Pulse.Lib.Send.fst(391,32-391,43): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(391,6-391,30): check_assert
; @Pulse.Lib.Send.fst(391,6-391,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(390,6-396,7): check_bind
; @Pulse.Lib.Send.fst(390,6-396,7): Tm_Bind
; @Pulse.Lib.Send.fst(390,6-396,7): check_bind
; @Pulse.Lib.Send.fst(390,6-396,7): Tm_Bind
; @Pulse.Lib.Send.fst(390,6-396,7): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(386,2-397,5): check_bind
; @Pulse.Lib.Send.fst(386,2-397,5): Tm_Bind
; @Pulse.Lib.Send.fst(386,2-397,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_in_same_process] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x7 (Tm_refine_c996cf62602f095fd3c99d481e0480d2 @x6 @x0))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x1 @x6))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(394,29-394,30); use=Pulse.Lib.Send.fst(394,29-394,30)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(394,29-394,30); use=Pulse.Lib.Send.fst(394,29-394,30)
       (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of @x0))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_in_same_process, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Send.in_same_process (Term) Term)
(declare-fun Pulse.Lib.Send.on_same_process (Term) Term)
(declare-fun Tm_abs_75eb05a635790394b710ed0b0d300f5d (Term) Term)
(declare-fun Tm_abs_9a2deb3021c0bd72d77691f5b0099562 (Term) Term)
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
; Equation for Pulse.Lib.Send.in_same_process
;;; Fact-ids: Name Pulse.Lib.Send.in_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(165,4-165,19); use=Pulse.Lib.Send.fsti(165,4-165,19)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Send.in_same_process @x0)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      Pulse.Lib.Loc.loc_id
      (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x0)))
    :pattern ((Pulse.Lib.Send.in_same_process @x0))
    :qid defn_equation_Pulse.Lib.Send.in_same_process))
  :named defn_equation_Pulse.Lib.Send.in_same_process))
; Equation for Pulse.Lib.Send.on_same_process
;;; Fact-ids: Name Pulse.Lib.Send.on_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fst(400,4-400,19); use=Pulse.Lib.Send.fst(400,4-400,19)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Send.on_same_process @x0)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      Pulse.Lib.Loc.loc_id
      (Tm_abs_9a2deb3021c0bd72d77691f5b0099562 @x0)))
    :pattern ((Pulse.Lib.Send.on_same_process @x0))
    :qid defn_equation_Pulse.Lib.Send.on_same_process))
  :named defn_equation_Pulse.Lib.Send.on_same_process))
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
; Equation for Pulse.Lib.Send.in_same_process
;;; Fact-ids: Name Pulse.Lib.Send.in_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(165,4-165,19); use=Pulse.Lib.Send.fsti(165,4-165,19)
  (forall ((@x0 Term))
   (! (=
     (Valid (Pulse.Lib.Send.in_same_process @x0))
     ;; def=Pulse.Lib.Send.fsti(165,42-165,97); use=Pulse.Lib.Send.fsti(165,42-165,97)
     (Valid
      ;; def=Pulse.Lib.Send.fsti(165,42-165,97); use=Pulse.Lib.Send.fsti(165,42-165,97)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       Pulse.Lib.Loc.loc_id
       (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x0))))
    :pattern ((Pulse.Lib.Send.in_same_process @x0))
    :qid equation_Pulse.Lib.Send.in_same_process))
  :named equation_Pulse.Lib.Send.in_same_process))
; Equation for Pulse.Lib.Send.on_same_process
;;; Fact-ids: Name Pulse.Lib.Send.on_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fst(400,4-400,19); use=Pulse.Lib.Send.fst(400,4-400,19)
  (forall ((@x0 Term))
   (! (=
     (Valid (Pulse.Lib.Send.on_same_process @x0))
     ;; def=Pulse.Lib.Send.fst(401,2-401,40); use=Pulse.Lib.Send.fst(401,2-401,40)
     (Valid
      ;; def=Pulse.Lib.Send.fst(401,2-401,40); use=Pulse.Lib.Send.fst(401,2-401,40)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       Pulse.Lib.Loc.loc_id
       (Tm_abs_9a2deb3021c0bd72d77691f5b0099562 @x0))))
    :pattern ((Pulse.Lib.Send.on_same_process @x0))
    :qid equation_Pulse.Lib.Send.on_same_process))
  :named equation_Pulse.Lib.Send.on_same_process))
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
; interpretation_Tm_abs_75eb05a635790394b710ed0b0d300f5d
;;; Fact-ids: Name Pulse.Lib.Send.in_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(165,53-165,97); use=Pulse.Lib.Send.fsti(165,53-165,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.loc @x0)
      (Pulse.Lib.Core.pure
       (Prims.eq2
        U_zero
        Pulse.Lib.Loc.loc_id
        (Pulse.Lib.Loc.process_of @x0)
        (Pulse.Lib.Loc.process_of @x1)))))
    :pattern ((ApplyTT (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x1) @x0))
    :qid interpretation_Tm_abs_75eb05a635790394b710ed0b0d300f5d))
  :named interpretation_Tm_abs_75eb05a635790394b710ed0b0d300f5d))
; interpretation_Tm_abs_9a2deb3021c0bd72d77691f5b0099562
;;; Fact-ids: Name Pulse.Lib.Send.on_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fst(401,13-401,40); use=Pulse.Lib.Send.fst(401,13-401,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_9a2deb3021c0bd72d77691f5b0099562 @x1) @x0)
     (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Send.in_same_process @x0) (Pulse.Lib.Core.on @x0 @x1)))
    :pattern ((ApplyTT (Tm_abs_9a2deb3021c0bd72d77691f5b0099562 @x1) @x0))
    :qid interpretation_Tm_abs_9a2deb3021c0bd72d77691f5b0099562))
  :named interpretation_Tm_abs_9a2deb3021c0bd72d77691f5b0099562))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.in_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(165,4-165,19); use=Pulse.Lib.Send.fsti(165,4-165,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     (HasType (Pulse.Lib.Send.in_same_process @x0) Pulse.Lib.Core.timeless_slprop))
    :pattern ((Pulse.Lib.Send.in_same_process @x0))
    :qid typing_Pulse.Lib.Send.in_same_process))
  :named typing_Pulse.Lib.Send.in_same_process))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.on_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fst(400,4-400,19); use=Pulse.Lib.Send.fst(400,4-400,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Send.on_same_process @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Send.on_same_process @x0))
    :qid typing_Pulse.Lib.Send.on_same_process))
  :named typing_Pulse.Lib.Send.on_same_process))
; typing_Tm_abs_75eb05a635790394b710ed0b0d300f5d
;;; Fact-ids: Name Pulse.Lib.Send.in_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(165,53-165,97); use=Pulse.Lib.Send.fsti(165,53-165,97)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_75eb05a635790394b710ed0b0d300f5d @x0)
     Tm_arrow_23a195642641a8d79304790543c7b830)
    :pattern ((Tm_abs_75eb05a635790394b710ed0b0d300f5d @x0))
    :qid typing_Tm_abs_75eb05a635790394b710ed0b0d300f5d))
  :named typing_Tm_abs_75eb05a635790394b710ed0b0d300f5d))
; typing_Tm_abs_9a2deb3021c0bd72d77691f5b0099562
;;; Fact-ids: Name Pulse.Lib.Send.on_same_process; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fst(401,13-401,40); use=Pulse.Lib.Send.fst(401,13-401,40)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_9a2deb3021c0bd72d77691f5b0099562 @x0)
     Tm_arrow_23a195642641a8d79304790543c7b830)
    :pattern ((Tm_abs_9a2deb3021c0bd72d77691f5b0099562 @x0))
    :qid typing_Tm_abs_9a2deb3021c0bd72d77691f5b0099562))
  :named typing_Tm_abs_9a2deb3021c0bd72d77691f5b0099562))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p: Pulse.Lib.Core.timeless_slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Send.on_same_process p) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Send.on_same_process p ==
;         (exists* (l: Pulse.Lib.Loc.loc_id).
;             Pulse.Lib.Send.in_same_process l ** Pulse.Lib.Core.on l p) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_on_same_process’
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
      (HasType @x0 Pulse.Lib.Core.timeless_slprop)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Send.fst(422,2-422,77)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Send.fsti(220,8-220,38); use=Pulse.Lib.Send.fst(422,2-422,77)
              (or
               label_2
               ;; def=Pulse.Lib.Send.fsti(220,8-220,38); use=Pulse.Lib.Send.fst(422,2-422,77)
               (Valid
                ;; def=Pulse.Lib.Send.fsti(220,8-220,38); use=Pulse.Lib.Send.fst(422,2-422,77)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Send.on_same_process @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Send.fst(422,2-422,77)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Send.fst(422,2-422,77)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Send.fst(422,2-422,77)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Send.fst(422,2-422,77)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Send.fst(422,2-422,77)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=Pulse.Lib.Send.fst(422,14-422,77); use=Pulse.Lib.Send.fst(422,2-422,13)
             (=
              (Pulse.Lib.Send.on_same_process @x0)
              (Pulse.Lib.Core.op_exists_Star
               U_zero
               Pulse.Lib.Loc.loc_id
               (Tm_abs_9a2deb3021c0bd72d77691f5b0099562 @x0))))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Send.fst(422,2-422,77)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Send.fst(422,2-422,77)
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

; QUERY ID: (Pulse.Lib.Send.timeless_on_same_process, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9c506cf0c3c802ea432a612dbb14622d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2)))
    :qid refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; haseq for Tm_refine_9c506cf0c3c802ea432a612dbb14622d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0))))
    :qid haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))
(declare-fun Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0))
  :named refinement_kinding_Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (=
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x2))
       (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0))
  :named refinement_interpretation_Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0))
; haseq for Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0 @x0 @x1))))
    :qid haseqTm_refine_85024bd01b45aaffc0cee3fd2df0bce0))
  :named haseqTm_refine_85024bd01b45aaffc0cee3fd2df0bce0))
(declare-fun Tm_refine_256c5bdeb129a98f56fb762306c5efb6 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_256c5bdeb129a98f56fb762306c5efb6))
  :named refinement_kinding_Tm_refine_256c5bdeb129a98f56fb762306c5efb6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (= @x2 (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_256c5bdeb129a98f56fb762306c5efb6))
  :named refinement_interpretation_Tm_refine_256c5bdeb129a98f56fb762306c5efb6))
; haseq for Tm_refine_256c5bdeb129a98f56fb762306c5efb6
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x0 @x1))))
    :qid haseqTm_refine_256c5bdeb129a98f56fb762306c5efb6))
  :named haseqTm_refine_256c5bdeb129a98f56fb762306c5efb6))
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l1 == Pulse.Lib.Loc.process_of l'})
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (l: FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (l1': FStar.Ghost.erased Pulse.Lib.Loc.loc_id)
;   (__: Prims.squash (Pulse.Lib.Loc.process_of l1' == Pulse.Lib.Loc.process_of l)) (__: Prims.unit)
;   (__: Prims.squash (l1 == l1')) (__: Prims.unit) (_: Prims.unit).
;   Pulse.Lib.Loc.process_of l2 == Pulse.Lib.Loc.process_of l
; Context: While encoding a query
; @Pulse.Lib.Send.fst(437,10-437,32): check_assert
; @Pulse.Lib.Send.fst(437,10-437,32): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(437,10-439,39): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(433,6-440,9): check_bind
; @Pulse.Lib.Send.fst(433,6-440,9): Tm_Bind
; @Pulse.Lib.Send.fst(432,6-440,9): check_bind
; @Pulse.Lib.Send.fst(432,6-440,9): Tm_Bind
; @Pulse.Lib.Send.fst(432,6-440,9): check_bind
; @Pulse.Lib.Send.fst(432,6-440,9): Tm_Bind
; @Pulse.Lib.Send.fst(431,32-431,43): check_assert
; @Pulse.Lib.Send.fst(431,32-431,43): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(431,6-431,30): check_assert
; @Pulse.Lib.Send.fst(431,6-431,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(430,32-430,41): check_assert
; @Pulse.Lib.Send.fst(430,32-430,41): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(430,6-430,30): check_assert
; @Pulse.Lib.Send.fst(430,6-430,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(429,6-440,9): check_bind
; @Pulse.Lib.Send.fst(429,6-440,9): Tm_Bind
; @Pulse.Lib.Send.fst(429,6-440,9): check_bind
; @Pulse.Lib.Send.fst(429,6-440,9): Tm_Bind
; @Pulse.Lib.Send.fst(429,6-440,9): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(425,2-441,5): check_bind
; @Pulse.Lib.Send.fst(425,2-441,5): Tm_Bind
; @Pulse.Lib.Send.fst(425,2-441,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_on_same_process] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x7 (FStar.Ghost.erased U_zero Pulse.Lib.Loc.loc_id))
       (HasType @x8 (Tm_refine_85024bd01b45aaffc0cee3fd2df0bce0 @x7 @x6))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Tm_refine_256c5bdeb129a98f56fb762306c5efb6 @x1 @x7))
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit))
      (or
       label_1
       (=
        (Pulse.Lib.Loc.process_of @x2)
        (Pulse.Lib.Loc.process_of (FStar.Ghost.reveal U_zero Pulse.Lib.Loc.loc_id @x6)))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_on_same_process, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9c506cf0c3c802ea432a612dbb14622d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2)))
    :qid refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; haseq for Tm_refine_9c506cf0c3c802ea432a612dbb14622d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0))))
    :qid haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))
(declare-fun Tm_refine_dab837b6b7f5f80956acf377e4e80804 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_dab837b6b7f5f80956acf377e4e80804 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dab837b6b7f5f80956acf377e4e80804 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dab837b6b7f5f80956acf377e4e80804))
  :named refinement_kinding_Tm_refine_dab837b6b7f5f80956acf377e4e80804))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dab837b6b7f5f80956acf377e4e80804 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (=
       @x2
       (FStar.Ghost.reveal
        (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (Pulse.Lib.Send.is_send @x3)
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dab837b6b7f5f80956acf377e4e80804 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_dab837b6b7f5f80956acf377e4e80804))
  :named refinement_interpretation_Tm_refine_dab837b6b7f5f80956acf377e4e80804))
; haseq for Tm_refine_dab837b6b7f5f80956acf377e4e80804
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dab837b6b7f5f80956acf377e4e80804 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dab837b6b7f5f80956acf377e4e80804 @x0 @x1 @x2))))
    :qid haseqTm_refine_dab837b6b7f5f80956acf377e4e80804))
  :named haseqTm_refine_dab837b6b7f5f80956acf377e4e80804))
; Encoding query formula : forall (p: Pulse.Lib.Core.slprop) (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l1 == Pulse.Lib.Loc.process_of l'})
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_inst6: FStar.Ghost.erased (Pulse.Lib.Send.is_send p)) (inst: Pulse.Lib.Send.is_send p)
;   (__: Prims.squash (inst == _inst6)) (__: Prims.unit).
;   Pulse.Lib.Loc.process_of l1 == Pulse.Lib.Loc.process_of l2
; Context: While encoding a query
; @Pulse.Lib.Send.fst(470,4-470,21): st
; @Pulse.Lib.Send.fst(470,4-470,21): Tm_ST
; @Pulse.Lib.Send.fst(470,4-476,5): check_bind
; @Pulse.Lib.Send.fst(470,4-476,5): Tm_Bind
; @Pulse.Lib.Send.fst(470,4-476,5): check_bind
; @Pulse.Lib.Send.fst(470,4-476,5): Tm_Bind
; @Pulse.Lib.Send.fst(469,4-476,5): check_bind
; @Pulse.Lib.Send.fst(469,4-476,5): Tm_Bind
; @Pulse.Lib.Send.fst(469,4-476,5): check_bind
; @Pulse.Lib.Send.fst(469,4-476,5): Tm_Bind
; @Pulse.Lib.Send.fst(467,41-476,5): check_bind
; @Pulse.Lib.Send.fst(467,41-476,5): check_tot_bind
; @Pulse.Lib.Send.fst(467,41-476,5): Tm_TotBind
; @Pulse.Lib.Send.fst(467,4-467,40): check_assert
; @Pulse.Lib.Send.fst(467,4-467,40): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(466,4-466,21): check_assert
; @Pulse.Lib.Send.fst(466,4-466,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(465,4-476,5): check_bind
; @Pulse.Lib.Send.fst(465,4-476,5): Tm_Bind
; @Pulse.Lib.Send.fst(465,4-476,5): check_bind
; @Pulse.Lib.Send.fst(465,4-476,5): Tm_Bind
; @Pulse.Lib.Send.fst(465,4-476,5): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(464,2-477,3): check_bind
; @Pulse.Lib.Send.fst(464,2-477,3): Tm_Bind
; @Pulse.Lib.Send.fst(464,2-477,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.is_send_sendable] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Loc.loc_id)
       (HasType @x2 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType
        @x6
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
         (Pulse.Lib.Send.is_send @x0)))
       (HasType @x7 (Pulse.Lib.Send.is_send @x0))
       (HasType @x8 (Tm_refine_dab837b6b7f5f80956acf377e4e80804 @x7 @x0 @x6))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.Send.fst(470,4-470,21); use=Pulse.Lib.Send.fst(470,4-470,21)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(470,4-470,21); use=Pulse.Lib.Send.fst(470,4-470,21)
       (= (Pulse.Lib.Loc.process_of @x1) (Pulse.Lib.Loc.process_of @x2))))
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

; QUERY ID: (Pulse.Lib.Send.is_send_sendable, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.stt_div (Universe Term Term Term) Term)
(declare-fun Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d () Term)
(declare-fun Tm_refine_d6df174ae7e1136597753aa5dae173fe (Term) Term)
; haseq for Tm_refine_d6df174ae7e1136597753aa5dae173fe
;;; Fact-ids: Name Pulse.Lib.Core.fork_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,50); use=Pulse.Lib.Core.fsti(660,7-660,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x0))))
    :qid haseqTm_refine_d6df174ae7e1136597753aa5dae173fe))
  :named haseqTm_refine_d6df174ae7e1136597753aa5dae173fe))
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
;;; Fact-ids: Name Pulse.Lib.Core.fork_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,50); use=Pulse.Lib.Core.fsti(660,7-660,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Core.fsti(660,19-660,48); use=Pulse.Lib.Core.fsti(660,19-660,48)
      (= (Pulse.Lib.Loc.process_of @x1) (Pulse.Lib.Loc.process_of @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x2)))
    :qid refinement_interpretation_Tm_refine_d6df174ae7e1136597753aa5dae173fe))
  :named refinement_interpretation_Tm_refine_d6df174ae7e1136597753aa5dae173fe))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.fork_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(660,7-660,50); use=Pulse.Lib.Core.fsti(660,7-660,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d6df174ae7e1136597753aa5dae173fe))
  :named refinement_kinding_Tm_refine_d6df174ae7e1136597753aa5dae173fe))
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
; typing_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d
;;; Fact-ids: Name Pulse.Lib.Core.fork_core; Namespace Pulse.Lib.Core
(assert
 (! (HasType Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
  :named typing_Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d))
(push) ;; push{1
(declare-fun label_1 () Bool)


; _: unit   -> divergent fn        requires pre        ensures emp
(declare-fun Tm_arrow_260c75f52ef67bf1181b1d881b8fb918 (Term) Term)
; kinding_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(482,7-482,22); use=Pulse.Lib.Send.fst(482,7-482,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_260c75f52ef67bf1181b1d881b8fb918 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_260c75f52ef67bf1181b1d881b8fb918 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918))
  :named kinding_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(482,7-482,22); use=Pulse.Lib.Send.fst(482,7-482,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_260c75f52ef67bf1181b1d881b8fb918 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_260c75f52ef67bf1181b1d881b8fb918 @x2)))
    :qid Pulse.Lib.Send_pre_typing_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918))
  :named Pulse.Lib.Send_pre_typing_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918))
; interpretation_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fst(482,7-482,22); use=Pulse.Lib.Send.fst(482,7-482,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_260c75f52ef67bf1181b1d881b8fb918 @x1))
     (and
      ;; def=Pulse.Lib.Send.fst(482,7-482,22); use=Pulse.Lib.Send.fst(482,7-482,22)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.unit)
         (HasType
          (ApplyTT @x0 @x2)
          (Pulse.Lib.Core.stt_div U_zero Prims.unit @x1 Tm_abs_74f0d195a0837a3248dc4a1e6d211d6d)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_260c75f52ef67bf1181b1d881b8fb918 @x1)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_260c75f52ef67bf1181b1d881b8fb918))

; Encoding query formula : forall (pre: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.is_send pre)
;   (f:
;   (_: Prims.unit
;       -> divergent fn
;            requires pre
;            ensures Pulse.Lib.Core.emp))
;   (l: Pulse.Lib.Loc.loc_id)
;   (__: Prims.unit)
;   (_: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l' == Pulse.Lib.Loc.process_of l}).
;   Pulse.Lib.Loc.process_of _ == Pulse.Lib.Loc.process_of l
; Context: While encoding a query
; @Pulse.Lib.Send.fst(487,4-487,26): check_assert
; @Pulse.Lib.Send.fst(487,4-487,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Send.fst(487,4-489,9): Tm_ForwardJumpLabel
; @Pulse.Lib.Send.fst(486,2-490,3): check_bind
; @Pulse.Lib.Send.fst(486,2-490,3): Tm_Bind
; @Pulse.Lib.Send.fst(484,1-490,3): check_bind
; @Pulse.Lib.Send.fst(484,1-490,3): Tm_Bind
; @Pulse.Lib.Send.fst(484,1-490,3): check_tot_bind
; @Pulse.Lib.Send.fst(484,1-490,3): Tm_TotBind
; @Pulse.Lib.Send.fst(484,1-490,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Send.fork'] (...)’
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
       (HasType @x1 (Pulse.Lib.Send.is_send @x0))
       (HasType @x2 (Tm_arrow_260c75f52ef67bf1181b1d881b8fb918 @x0))
       (HasType @x3 Pulse.Lib.Loc.loc_id)
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_d6df174ae7e1136597753aa5dae173fe @x3)))
      ;; def=Pulse.Lib.Send.fst(487,25-487,26); use=Pulse.Lib.Send.fst(487,25-487,26)
      (or
       label_1
       ;; def=Pulse.Lib.Send.fst(487,25-487,26); use=Pulse.Lib.Send.fst(487,25-487,26)
       (= (Pulse.Lib.Loc.process_of @x5) (Pulse.Lib.Loc.process_of @x3))))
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

; QUERY ID: (Pulse.Lib.Send.fork', 1)
; STATUS: unsat
