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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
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
(declare-fun Pulse.Lib.Primitives.cond (Term Term Term) Term)
(declare-fun Pulse.Lib.Send.is_send_across (Term Term Term) Term)
(declare-fun Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 (Term Term) Term)
; _: Pulse.Lib.Loc.loc_id -> b
(declare-fun Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e (Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; l: Pulse.Lib.Loc.loc_id -> l': Pulse.Lib.Loc.loc_id{g l == g l'}   -> ghost fn        requires Pulse.Lib.Core.on l p        ensures Pulse.Lib.Core.on l' p
(declare-fun Tm_arrow_98df6b662e2a6f23d0631625934df29a (Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for Pulse.Lib.Primitives.cond
;;; Fact-ids: Name Pulse.Lib.Primitives.cond; Namespace Pulse.Lib.Primitives
(assert
 (! ;; def=Pulse.Lib.Primitives.fsti(45,4-45,8); use=Pulse.Lib.Primitives.fsti(45,4-45,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Primitives.cond @x0 @x1 @x2)
     (let ((@lb3 @x0)) (ite (= @lb3 (BoxBool true)) @x1 @x2)))
    :pattern ((Pulse.Lib.Primitives.cond @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Primitives.cond))
  :named equation_Pulse.Lib.Primitives.cond))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Pulse.Lib.Primitives.cond; Namespace Pulse.Lib.Primitives
(assert
 (! ;; def=Pulse.Lib.Primitives.fsti(45,4-45,8); use=Pulse.Lib.Primitives.fsti(45,4-45,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.bool)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Primitives.cond @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Primitives.cond @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Primitives.cond))
  :named typing_Pulse.Lib.Primitives.cond))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (b': Type0)
;   (g: (_: Pulse.Lib.Loc.loc_id -> b'))
;   (c: Prims.bool)
;   (a: Pulse.Lib.Core.slprop)
;   (b: Pulse.Lib.Core.slprop)
;   (da: Pulse.Lib.Send.is_send_across g a)
;   (db: Pulse.Lib.Send.is_send_across g b).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (Pulse.Lib.Send.is_send_across g (Pulse.Lib.Primitives.cond c a b))).
;     (forall (x: Pulse.Lib.Send.is_send_across g (Pulse.Lib.Primitives.cond c a b)).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (c == true ==>
;       (forall (l: Pulse.Lib.Loc.loc_id) (l': Pulse.Lib.Loc.loc_id{g l == g l'}).
;           a == Pulse.Lib.Primitives.cond c a b /\
;           (forall (_: Prims.unit). a == Pulse.Lib.Primitives.cond c a b))) /\
;     (~(c = true) ==>
;       (forall (b: Prims.bool).
;           c == b ==>
;           (forall (l: Pulse.Lib.Loc.loc_id) (l': Pulse.Lib.Loc.loc_id{g l == g l'}).
;               b == Pulse.Lib.Primitives.cond c a b /\
;               (forall (_: Prims.unit). b == Pulse.Lib.Primitives.cond c a b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_send_across_cond’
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
       (HasType @x2 Prims.bool)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Pulse.Lib.Core.slprop)
       (HasType @x5 (Pulse.Lib.Send.is_send_across @x0 @x1 @x3))
       (HasType @x6 (Pulse.Lib.Send.is_send_across @x0 @x1 @x4)))
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType
           @x7
           (Prims.pure_post
            (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
            (Pulse.Lib.Send.is_send_across @x0 @x1 (Pulse.Lib.Primitives.cond @x2 @x3 @x4))))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.CancellableInvariant.fst(39,2-39,22)
          (forall ((@x8 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.CancellableInvariant.fst(39,2-39,22)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.CancellableInvariant.fst(39,2-39,22)
             (ApplyTT @x7 @x8))
            :pattern ((ApplyTT @x7 @x8))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.CancellableInvariant.fst(39,2-39,22)
         (and
          (implies
           ;; def=Pulse.Lib.CancellableInvariant.fst(37,48-39,6); use=Pulse.Lib.CancellableInvariant.fst(39,5-39,6)
           (= @x2 (BoxBool true))
           ;; def=Pulse.Lib.CancellableInvariant.fst(39,12-39,14); use=Pulse.Lib.CancellableInvariant.fst(39,12-39,14)
           (forall ((@x8 Term) (@x9 Term))
            (! (implies
              (and
               (HasType @x8 Pulse.Lib.Loc.loc_id)
               (HasType @x9 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x8)))
              ;; def=Pulse.Lib.CancellableInvariant.fst(39,12-39,14); use=Pulse.Lib.CancellableInvariant.fst(39,12-39,14)
              (and
               ;; def=Pulse.Lib.CancellableInvariant.fst(37,50-38,33); use=Pulse.Lib.CancellableInvariant.fst(39,12-39,14)
               (or
                label_1
                ;; def=Pulse.Lib.CancellableInvariant.fst(37,50-38,33); use=Pulse.Lib.CancellableInvariant.fst(39,12-39,14)
                (= @x3 (Pulse.Lib.Primitives.cond @x2 @x3 @x4)))
               ;; def=Pulse.Lib.CancellableInvariant.fst(39,12-39,14); use=Pulse.Lib.CancellableInvariant.fst(39,12-39,14)
               (forall ((@x10 Term))
                (! (implies
                  (HasType @x10 Prims.unit)
                  ;; def=Pulse.Lib.CancellableInvariant.fst(37,50-38,33); use=Pulse.Lib.CancellableInvariant.fst(39,12-39,14)
                  (or
                   label_2
                   ;; def=Pulse.Lib.CancellableInvariant.fst(37,50-38,33); use=Pulse.Lib.CancellableInvariant.fst(39,12-39,14)
                   (= @x3 (Pulse.Lib.Primitives.cond @x2 @x3 @x4))))
                 :qid @query.4))))
             :qid @query.3)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.CancellableInvariant.fst(39,2-39,22)
           (not
            ;; def=Pulse.Lib.CancellableInvariant.fst(37,48-39,6); use=Pulse.Lib.CancellableInvariant.fst(39,5-39,6)
            (= @x2 (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.CancellableInvariant.fst(39,2-39,22)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 Prims.bool)
               ;; def=Pulse.Lib.CancellableInvariant.fst(37,48-39,22); use=Pulse.Lib.CancellableInvariant.fst(39,5-39,22)
               (= @x2 @x8))
              ;; def=Pulse.Lib.CancellableInvariant.fst(39,20-39,22); use=Pulse.Lib.CancellableInvariant.fst(39,20-39,22)
              (forall ((@x9 Term) (@x10 Term))
               (! (implies
                 (and
                  (HasType @x9 Pulse.Lib.Loc.loc_id)
                  (HasType @x10 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x9)))
                 ;; def=Pulse.Lib.CancellableInvariant.fst(39,20-39,22); use=Pulse.Lib.CancellableInvariant.fst(39,20-39,22)
                 (and
                  ;; def=Pulse.Lib.CancellableInvariant.fst(37,52-38,33); use=Pulse.Lib.CancellableInvariant.fst(39,20-39,22)
                  (or
                   label_3
                   ;; def=Pulse.Lib.CancellableInvariant.fst(37,52-38,33); use=Pulse.Lib.CancellableInvariant.fst(39,20-39,22)
                   (= @x4 (Pulse.Lib.Primitives.cond @x2 @x3 @x4)))
                  ;; def=Pulse.Lib.CancellableInvariant.fst(39,20-39,22); use=Pulse.Lib.CancellableInvariant.fst(39,20-39,22)
                  (forall ((@x11 Term))
                   (! (implies
                     (HasType @x11 Prims.unit)
                     ;; def=Pulse.Lib.CancellableInvariant.fst(37,52-38,33); use=Pulse.Lib.CancellableInvariant.fst(39,20-39,22)
                     (or
                      label_4
                      ;; def=Pulse.Lib.CancellableInvariant.fst(37,52-38,33); use=Pulse.Lib.CancellableInvariant.fst(39,20-39,22)
                      (= @x4 (Pulse.Lib.Primitives.cond @x2 @x3 @x4))))
                    :qid @query.7))))
                :qid @query.6)))
             :qid @query.5)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.is_send_across_cond, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Slash_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
; Constructor
(declare-fun Pulse.Lib.CancellableInvariant.Mkcinv (Term Term) Term)
; Projector
(declare-fun Pulse.Lib.CancellableInvariant.Mkcinv_@i (Term) Term)
; Projector
(declare-fun Pulse.Lib.CancellableInvariant.Mkcinv_@r (Term) Term)
; Constructor
(declare-fun Pulse.Lib.CancellableInvariant.cinv () Term)
(declare-fun Pulse.Lib.GhostReference.ref (Universe Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_9e0f88e4acb351412af94f4da769e2c3 () Term)
; Discriminator definition
(define-fun is-Pulse.Lib.CancellableInvariant.Mkcinv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (Pulse.Lib.CancellableInvariant.Mkcinv
    (Pulse.Lib.CancellableInvariant.Mkcinv_@i __@x0)
    (Pulse.Lib.CancellableInvariant.Mkcinv_@r __@x0)))))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-24,9); use=Pulse.Lib.CancellableInvariant.fst(24,5-24,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 110 (Term_constr_id (Pulse.Lib.CancellableInvariant.Mkcinv @x0 @x1)))
    :pattern ((Pulse.Lib.CancellableInvariant.Mkcinv @x0 @x1))
    :qid constructor_distinct_Pulse.Lib.CancellableInvariant.Mkcinv))
  :named constructor_distinct_Pulse.Lib.CancellableInvariant.Mkcinv))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! (= 104 (Term_constr_id Pulse.Lib.CancellableInvariant.cinv))
  :named constructor_distinct_Pulse.Lib.CancellableInvariant.cinv))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-24,9); use=Pulse.Lib.CancellableInvariant.fst(24,5-24,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.CancellableInvariant.Mkcinv @x1 @x2)
      Pulse.Lib.CancellableInvariant.cinv)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.iname)
      (HasTypeFuel @u0 @x2 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.CancellableInvariant.Mkcinv @x1 @x2)
       Pulse.Lib.CancellableInvariant.cinv))
    :qid data_elim_Pulse.Lib.CancellableInvariant.Mkcinv))
  :named data_elim_Pulse.Lib.CancellableInvariant.Mkcinv))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-24,9); use=Pulse.Lib.CancellableInvariant.fst(24,5-24,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.iname)
      (HasTypeFuel @u0 @x2 (Pulse.Lib.GhostReference.ref U_zero Prims.bool)))
     (HasTypeFuel
      @u0
      (Pulse.Lib.CancellableInvariant.Mkcinv @x1 @x2)
      Pulse.Lib.CancellableInvariant.cinv))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.CancellableInvariant.Mkcinv @x1 @x2)
       Pulse.Lib.CancellableInvariant.cinv))
    :qid data_typing_intro_Pulse.Lib.CancellableInvariant.Mkcinv@tok))
  :named data_typing_intro_Pulse.Lib.CancellableInvariant.Mkcinv@tok))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-24,9); use=Pulse.Lib.CancellableInvariant.fst(24,5-24,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Lib.CancellableInvariant.cinv)
     (is-Pulse.Lib.CancellableInvariant.Mkcinv @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Lib.CancellableInvariant.cinv))
    :qid fuel_guarded_inversion_Pulse.Lib.CancellableInvariant.cinv))
  :named fuel_guarded_inversion_Pulse.Lib.CancellableInvariant.cinv))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
; haseq for Tm_refine_9e0f88e4acb351412af94f4da769e2c3
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_9e0f88e4acb351412af94f4da769e2c3))
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! (HasType Pulse.Lib.CancellableInvariant.cinv (Tm_type U_zero))
  :named kinding_Pulse.Lib.CancellableInvariant.cinv@tok))
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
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
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-24,9); use=Pulse.Lib.CancellableInvariant.fst(24,5-24,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.CancellableInvariant.Mkcinv_@i (Pulse.Lib.CancellableInvariant.Mkcinv @x0 @x1))
     @x0)
    :pattern ((Pulse.Lib.CancellableInvariant.Mkcinv @x0 @x1))
    :qid projection_inverse_Pulse.Lib.CancellableInvariant.Mkcinv_@i))
  :named projection_inverse_Pulse.Lib.CancellableInvariant.Mkcinv_@i))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-24,9); use=Pulse.Lib.CancellableInvariant.fst(24,5-24,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.CancellableInvariant.Mkcinv_@r (Pulse.Lib.CancellableInvariant.Mkcinv @x0 @x1))
     @x1)
    :pattern ((Pulse.Lib.CancellableInvariant.Mkcinv @x0 @x1))
    :qid projection_inverse_Pulse.Lib.CancellableInvariant.Mkcinv_@r))
  :named projection_inverse_Pulse.Lib.CancellableInvariant.Mkcinv_@r))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (HasType Tm_refine_9e0f88e4acb351412af94f4da769e2c3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant; Name Pulse.Lib.CancellableInvariant.Mkcinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-24,9); use=Pulse.Lib.CancellableInvariant.fst(24,5-24,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.CancellableInvariant.Mkcinv @x1 @x2)
      Pulse.Lib.CancellableInvariant.cinv)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Lib.CancellableInvariant.Mkcinv @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.CancellableInvariant.Mkcinv @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.CancellableInvariant.Mkcinv @x1 @x2)
       Pulse.Lib.CancellableInvariant.cinv))
    :qid subterm_ordering_Pulse.Lib.CancellableInvariant.Mkcinv))
  :named subterm_ordering_Pulse.Lib.CancellableInvariant.Mkcinv))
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
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostReference.ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(29,4-29,7); use=Pulse.Lib.GhostReference.fsti(29,4-29,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.GhostReference.ref @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostReference.ref @u0 @x1))
    :qid typing_Pulse.Lib.GhostReference.ref))
  :named typing_Pulse.Lib.GhostReference.ref))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Pulse.Lib.CancellableInvariant.cinv) (p: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *) p /. 2.0R >. 0.0R
; Context: While encoding a query
; While typechecking the top-level declaration ‘let active’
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
       (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x1 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fst(54,29-54,40)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fst(54,29-54,40)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fst(54,29-54,40)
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.active, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Pulse.Lib.CancellableInvariant.cinv) (p: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *) p /. 2.0R >. 0.0R
; Context: While encoding a query
; While typechecking the top-level declaration ‘let placeless_active’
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
       (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x1 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fst(54,29-54,40)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fst(56,27-56,52)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fst(56,27-56,52)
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.placeless_active, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r (Term) Term)
(declare-fun Pulse.Lib.CancellableInvariant.active (Term Term) Term)
(declare-fun Pulse.Lib.GhostReference.has_pts_to_ref (Universe Term) Term)
(declare-fun Pulse.Lib.GhostReference.pts_to (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 (Universe Universe Term) Term)
(declare-fun Tm_abs_7149018e87410ba489cccc83b2d3ee99 (Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 (Universe Universe Term Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 (Universe Universe) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_52192ccf60b005b8beaea0609420ebda (Term Term Universe Universe) Term)
; r: ref a -> v: a -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 (Universe Term) Term)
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
; interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u1 @x2))
     (and
      ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Pulse.Lib.GhostReference.ref @u1 @x2))
          (HasType @x4 PulseCore.FractionalPermission.perm)
          (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Pulse.Lib.GhostReference.ref @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6.2))
      ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Pulse.Lib.GhostReference.ref @u1 @x2))
          (HasType @x4 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u1 @x2)))
    :qid Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6))
  :named Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6))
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
; Equation for Pulse.Lib.CancellableInvariant.active
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.active; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,4-54,10); use=Pulse.Lib.CancellableInvariant.fst(54,4-54,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.CancellableInvariant.active @x0 @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
           (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
          Prims.bool)
         (Pulse.Lib.GhostReference.has_pts_to_ref U_zero Prims.bool))
        (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x0))
       (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)))
      (BoxBool true)))
    :pattern ((Pulse.Lib.CancellableInvariant.active @x0 @x1))
    :qid equation_Pulse.Lib.CancellableInvariant.active))
  :named equation_Pulse.Lib.CancellableInvariant.active))
; Equation for Pulse.Lib.GhostReference.has_pts_to_ref
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(46,9-46,23); use=Pulse.Lib.GhostReference.fsti(46,9-46,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.GhostReference.has_pts_to_ref @u0 @x1)
     (Pulse.Class.PtsTo.Mkhas_pts_to
      U_zero
      @u0
      (Pulse.Lib.GhostReference.ref @u0 @x1)
      @x1
      (Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u0 @x1)))
    :pattern ((Pulse.Lib.GhostReference.has_pts_to_ref @u0 @x1))
    :qid equation_Pulse.Lib.GhostReference.has_pts_to_ref))
  :named equation_Pulse.Lib.GhostReference.has_pts_to_ref))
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
; interpretation_Tm_abs_7149018e87410ba489cccc83b2d3ee99
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(47,26-47,39); use=Pulse.Lib.GhostReference.fsti(47,26-47,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u3 @x4) @x0) @x1) @x2)
     (Pulse.Lib.GhostReference.pts_to @u3 @x4 @x0 @x1 @x2))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_7149018e87410ba489cccc83b2d3ee99))
  :named interpretation_Tm_abs_7149018e87410ba489cccc83b2d3ee99))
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
; kinding_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u0 @x1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u0 @x1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0))))
    :qid kinding_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6))
  :named kinding_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6))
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
; Lemma: Pulse.Lib.GhostReference.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.GhostReference.pts_to_timeless; Namespace Pulse.Lib.GhostReference
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.GhostReference.ref @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1))
     ;; def=Pulse.Lib.GhostReference.fsti(54,10-54,36); use=Pulse.Lib.GhostReference.fsti(54,10-54,36)
     (Valid
      ;; def=Pulse.Lib.GhostReference.fsti(54,10-54,36); use=Pulse.Lib.GhostReference.fsti(54,10-54,36)
      (Pulse.Lib.Core.timeless (Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.GhostReference.pts_to_timeless))
  :named lemma_Pulse.Lib.GhostReference.pts_to_timeless))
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
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-26,3); use=Pulse.Lib.CancellableInvariant.fst(26,2-26,3)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x0)
     (Pulse.Lib.CancellableInvariant.Mkcinv_@r @x0))
    :pattern ((Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x0))
    :qid proj_equation_Pulse.Lib.CancellableInvariant.Mkcinv_@r))
  :named proj_equation_Pulse.Lib.CancellableInvariant.Mkcinv_@r))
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
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-26,3); use=Pulse.Lib.CancellableInvariant.fst(26,2-26,3)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
     (HasType
      (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x0)
      (Pulse.Lib.GhostReference.ref U_zero Prims.bool)))
    :pattern ((Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x0))
    :qid typing_Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r))
  :named typing_Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r))
; free var typing
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.active; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,4-54,10); use=Pulse.Lib.CancellableInvariant.fst(54,4-54,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
      (HasType @x1 PulseCore.FractionalPermission.perm))
     (HasType (Pulse.Lib.CancellableInvariant.active @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.CancellableInvariant.active @x0 @x1))
    :qid typing_Pulse.Lib.CancellableInvariant.active))
  :named typing_Pulse.Lib.CancellableInvariant.active))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(46,9-46,23); use=Pulse.Lib.GhostReference.fsti(46,9-46,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.GhostReference.has_pts_to_ref @u0 @x1)
      (Pulse.Class.PtsTo.has_pts_to U_zero @u0 (Pulse.Lib.GhostReference.ref @u0 @x1) @x1)))
    :pattern ((Pulse.Lib.GhostReference.has_pts_to_ref @u0 @x1))
    :qid typing_Pulse.Lib.GhostReference.has_pts_to_ref))
  :named typing_Pulse.Lib.GhostReference.has_pts_to_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostReference.pts_to; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(38,4-38,10); use=Pulse.Lib.GhostReference.fsti(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.GhostReference.ref @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.GhostReference.pts_to))
  :named typing_Pulse.Lib.GhostReference.pts_to))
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
; typing_Tm_abs_7149018e87410ba489cccc83b2d3ee99
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(47,26-47,39); use=Pulse.Lib.GhostReference.fsti(47,26-47,39)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u0 @x1)
     (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u0 @x1))
    :pattern ((Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u0 @x1))
    :qid typing_Tm_abs_7149018e87410ba489cccc83b2d3ee99))
  :named typing_Tm_abs_7149018e87410ba489cccc83b2d3ee99))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Pulse.Lib.CancellableInvariant.cinv) (c: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.CancellableInvariant.active p c) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let active_timeless’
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
       (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x1 PulseCore.FractionalPermission.perm))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.CancellableInvariant.fst(58,26-58,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33); use=Pulse.Lib.CancellableInvariant.fst(58,26-58,28)
              (or
               label_2
               ;; def=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33); use=Pulse.Lib.CancellableInvariant.fst(58,26-58,28)
               (Valid
                ;; def=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33); use=Pulse.Lib.CancellableInvariant.fst(58,26-58,28)
                (Pulse.Lib.Core.timeless (Pulse.Lib.CancellableInvariant.active @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.CancellableInvariant.fst(58,26-58,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.CancellableInvariant.fst(58,26-58,28)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.CancellableInvariant.fst(58,26-58,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.CancellableInvariant.fst(58,26-58,28)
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.active_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i (Term) Term)
(declare-fun Pulse.Lib.CancellableInvariant.cinv_vp (Term Term) Term)
(declare-fun Pulse.Lib.CancellableInvariant.cinv_vp_aux (Term Term) Term)
(declare-fun Pulse.Lib.CancellableInvariant.iname_of (Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Inv.inv (Term Term) Term)
(declare-fun Tm_abs_b9eda3095cb0921075d5c81fd4f7b911 (Term Term) Term)
; b: Prims.bool -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b () Term)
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
; Equation for Pulse.Lib.CancellableInvariant.cinv_vp_aux
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv_vp_aux; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(33,4-33,15); use=Pulse.Lib.CancellableInvariant.fst(33,4-33,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.CancellableInvariant.cinv_vp_aux @x0 @x1)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      Prims.bool
      (Tm_abs_b9eda3095cb0921075d5c81fd4f7b911 @x0 @x1)))
    :pattern ((Pulse.Lib.CancellableInvariant.cinv_vp_aux @x0 @x1))
    :qid defn_equation_Pulse.Lib.CancellableInvariant.cinv_vp_aux))
  :named defn_equation_Pulse.Lib.CancellableInvariant.cinv_vp_aux))
; Equation for Pulse.Lib.CancellableInvariant.cinv_vp
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv_vp; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(49,4-49,11); use=Pulse.Lib.CancellableInvariant.fst(49,4-49,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.CancellableInvariant.cinv_vp @x0 @x1)
     (Pulse.Lib.CancellableInvariant.cinv_vp_aux
      (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x0)
      @x1))
    :pattern ((Pulse.Lib.CancellableInvariant.cinv_vp @x0 @x1))
    :qid equation_Pulse.Lib.CancellableInvariant.cinv_vp))
  :named equation_Pulse.Lib.CancellableInvariant.cinv_vp))
; Equation for Pulse.Lib.CancellableInvariant.cinv_vp_aux
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv_vp_aux; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(33,4-33,15); use=Pulse.Lib.CancellableInvariant.fst(33,4-33,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (Pulse.Lib.CancellableInvariant.cinv_vp_aux @x0 @x1))
     ;; def=Pulse.Lib.CancellableInvariant.fst(34,2-35,32); use=Pulse.Lib.CancellableInvariant.fst(34,2-35,32)
     (Valid
      ;; def=Pulse.Lib.CancellableInvariant.fst(34,2-35,32); use=Pulse.Lib.CancellableInvariant.fst(34,2-35,32)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       Prims.bool
       (Tm_abs_b9eda3095cb0921075d5c81fd4f7b911 @x0 @x1))))
    :pattern ((Pulse.Lib.CancellableInvariant.cinv_vp_aux @x0 @x1))
    :qid equation_Pulse.Lib.CancellableInvariant.cinv_vp_aux))
  :named equation_Pulse.Lib.CancellableInvariant.cinv_vp_aux))
; Equation for Pulse.Lib.CancellableInvariant.iname_of
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.iname_of; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(60,4-60,12); use=Pulse.Lib.CancellableInvariant.fst(60,4-60,12)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.CancellableInvariant.iname_of @x0)
     (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i @x0))
    :pattern ((Pulse.Lib.CancellableInvariant.iname_of @x0))
    :qid equation_Pulse.Lib.CancellableInvariant.iname_of))
  :named equation_Pulse.Lib.CancellableInvariant.iname_of))
; interpretation_Tm_abs_b9eda3095cb0921075d5c81fd4f7b911
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv_vp_aux; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(34,20-35,32); use=Pulse.Lib.CancellableInvariant.fst(34,20-35,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_b9eda3095cb0921075d5c81fd4f7b911 @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
            (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
           Prims.bool)
          (Pulse.Lib.GhostReference.has_pts_to_ref U_zero Prims.bool))
         @x1)
        (BoxReal 0.5))
       @x0)
      (Pulse.Lib.Primitives.cond @x0 @x2 (Pulse.Lib.Core.emp Dummy_value))))
    :pattern ((ApplyTT (Tm_abs_b9eda3095cb0921075d5c81fd4f7b911 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_b9eda3095cb0921075d5c81fd4f7b911))
  :named interpretation_Tm_abs_b9eda3095cb0921075d5c81fd4f7b911))
; kinding_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b
;;; Fact-ids: Name Pulse.Lib.Primitives.cas; Namespace Pulse.Lib.Primitives
(assert
 (! (HasType
   Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b))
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
; Projector equation
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(25,2-25,3); use=Pulse.Lib.CancellableInvariant.fst(25,2-25,3)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i @x0)
     (Pulse.Lib.CancellableInvariant.Mkcinv_@i @x0))
    :pattern ((Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i @x0))
    :qid proj_equation_Pulse.Lib.CancellableInvariant.Mkcinv_@i))
  :named proj_equation_Pulse.Lib.CancellableInvariant.Mkcinv_@i))
; free var typing
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(25,2-25,3); use=Pulse.Lib.CancellableInvariant.fst(25,2-25,3)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
     (HasType (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i @x0) Pulse.Lib.Core.iname))
    :pattern ((Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i @x0))
    :qid typing_Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i))
  :named typing_Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__i))
; free var typing
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv_vp; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(49,4-49,11); use=Pulse.Lib.CancellableInvariant.fst(49,4-49,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.CancellableInvariant.cinv) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.CancellableInvariant.cinv_vp @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.CancellableInvariant.cinv_vp @x0 @x1))
    :qid typing_Pulse.Lib.CancellableInvariant.cinv_vp))
  :named typing_Pulse.Lib.CancellableInvariant.cinv_vp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv_vp_aux; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(33,4-33,15); use=Pulse.Lib.CancellableInvariant.fst(33,4-33,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
      (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.CancellableInvariant.cinv_vp_aux @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.CancellableInvariant.cinv_vp_aux @x0 @x1))
    :qid typing_Pulse.Lib.CancellableInvariant.cinv_vp_aux))
  :named typing_Pulse.Lib.CancellableInvariant.cinv_vp_aux))
; free var typing
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.iname_of; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(60,4-60,12); use=Pulse.Lib.CancellableInvariant.fst(60,4-60,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
     (HasType (Pulse.Lib.CancellableInvariant.iname_of @x0) Pulse.Lib.Core.iname))
    :pattern ((Pulse.Lib.CancellableInvariant.iname_of @x0))
    :qid typing_Pulse.Lib.CancellableInvariant.iname_of))
  :named typing_Pulse.Lib.CancellableInvariant.iname_of))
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
;;; Fact-ids: Name Pulse.Lib.Inv.inv; Namespace Pulse.Lib.Inv
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(24,4-24,7); use=Pulse.Lib.Inv.fsti(24,4-24,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.iname) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Inv.inv @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Inv.inv @x0 @x1))
    :qid typing_Pulse.Lib.Inv.inv))
  :named typing_Pulse.Lib.Inv.inv))
; typing_Tm_abs_b9eda3095cb0921075d5c81fd4f7b911
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv_vp_aux; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(34,20-35,32); use=Pulse.Lib.CancellableInvariant.fst(34,20-35,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_b9eda3095cb0921075d5c81fd4f7b911 @x0 @x1)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_b9eda3095cb0921075d5c81fd4f7b911 @x0 @x1))
    :qid typing_Tm_abs_b9eda3095cb0921075d5c81fd4f7b911))
  :named typing_Tm_abs_b9eda3095cb0921075d5c81fd4f7b911))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c429bf47b0e74912aa5669c5d831485a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
      (= @x2 (Pulse.Lib.CancellableInvariant.Mkcinv @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; haseq for Tm_refine_c429bf47b0e74912aa5669c5d831485a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2))))
    :qid haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (i: Pulse.Lib.Core.iname)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.squash (c == Pulse.Lib.CancellableInvariant.Mkcinv i r)).
;   Pulse.Lib.Inv.inv i (Pulse.Lib.CancellableInvariant.cinv_vp_aux r v) ==
;   Pulse.Lib.Inv.inv (Pulse.Lib.CancellableInvariant.iname_of c)
;     (Pulse.Lib.CancellableInvariant.cinv_vp c v)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Pulse.Lib.Core.iname)
       (HasType @x5 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x6 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x5 @x4 @x1)))
      ;; def=Pulse.Lib.CancellableInvariant.fst(78,11-78,43); use=Pulse.Lib.CancellableInvariant.fst(78,11-78,43)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(78,11-78,43); use=Pulse.Lib.CancellableInvariant.fst(78,11-78,43)
       (=
        (Pulse.Lib.Inv.inv @x4 (Pulse.Lib.CancellableInvariant.cinv_vp_aux @x1 @x0))
        (Pulse.Lib.Inv.inv
         (Pulse.Lib.CancellableInvariant.iname_of @x5)
         (Pulse.Lib.CancellableInvariant.cinv_vp @x5 @x0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c429bf47b0e74912aa5669c5d831485a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
      (= @x2 (Pulse.Lib.CancellableInvariant.Mkcinv @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; haseq for Tm_refine_c429bf47b0e74912aa5669c5d831485a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2))))
    :qid haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (i: Pulse.Lib.Core.iname)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.squash (c == Pulse.Lib.CancellableInvariant.Mkcinv i r))
;   (__: Prims.unit).
;   1.0R /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(79,23-79,29): core_check_term
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): check_assert
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): check_assert
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): check_bind
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): check_assert
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): check_assert
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Pulse.Lib.Core.iname)
       (HasType @x5 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x6 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x5 @x4 @x1))
       (HasType @x7 Prims.unit))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c429bf47b0e74912aa5669c5d831485a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
      (= @x2 (Pulse.Lib.CancellableInvariant.Mkcinv @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; haseq for Tm_refine_c429bf47b0e74912aa5669c5d831485a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2))))
    :qid haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))


; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (i: Pulse.Lib.Core.iname)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.squash (c == Pulse.Lib.CancellableInvariant.Mkcinv i r))
;   (__: Prims.unit).
;   Pulse.Class.PtsTo.pts_to r true == Pulse.Class.PtsTo.pts_to c.r true
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Pulse.Lib.Core.iname)
       (HasType @x5 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x6 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x5 @x4 @x1))
       (HasType @x7 Prims.unit))
      ;; def=Pulse.Lib.CancellableInvariant.fst(54,17-79,29); use=Pulse.Lib.CancellableInvariant.fst(54,17-79,29)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(54,17-79,29); use=Pulse.Lib.CancellableInvariant.fst(54,17-79,29)
       (=
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
              (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
             Prims.bool)
            (Pulse.Lib.GhostReference.has_pts_to_ref U_zero Prims.bool))
           @x1)
          (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0)))
         (BoxBool true))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
              (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
             Prims.bool)
            (Pulse.Lib.GhostReference.has_pts_to_ref U_zero Prims.bool))
           (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x5))
          (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0)))
         (BoxBool true)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.subset (Universe Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Pulse.Lib.Core.inames_subset (Term Term) Term)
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c429bf47b0e74912aa5669c5d831485a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
      (= @x2 (Pulse.Lib.CancellableInvariant.Mkcinv @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; haseq for Tm_refine_c429bf47b0e74912aa5669c5d831485a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2))))
    :qid haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (i: Pulse.Lib.Core.iname)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.squash (c == Pulse.Lib.CancellableInvariant.Mkcinv i r))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(80,2-80,3): check_return
; @Pulse.Lib.CancellableInvariant.fst(80,2-80,3): Tm_Return
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): check_bind
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): check_assert
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): check_assert
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): check_bind
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): check_assert
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): check_assert
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Pulse.Lib.Core.iname)
       (HasType @x5 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x6 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x5 @x4 @x1))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c429bf47b0e74912aa5669c5d831485a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
      (= @x2 (Pulse.Lib.CancellableInvariant.Mkcinv @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; haseq for Tm_refine_c429bf47b0e74912aa5669c5d831485a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2))))
    :qid haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (i: Pulse.Lib.Core.iname)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.squash (c == Pulse.Lib.CancellableInvariant.Mkcinv i r))
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_Rewrite
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): check_bind
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): check_assert
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): check_assert
; @Pulse.Lib.CancellableInvariant.fst(79,2-79,58): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): check_bind
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): check_assert
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): check_assert
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Pulse.Lib.Core.iname)
       (HasType @x5 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x6 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x5 @x4 @x1))
       (HasType @x7 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c429bf47b0e74912aa5669c5d831485a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_kinding_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
      (= @x2 (Pulse.Lib.CancellableInvariant.Mkcinv @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named refinement_interpretation_Tm_refine_c429bf47b0e74912aa5669c5d831485a))
; haseq for Tm_refine_c429bf47b0e74912aa5669c5d831485a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(24,5-77,14); use=Pulse.Lib.CancellableInvariant.fst(77,11-77,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x0 @x1 @x2))))
    :qid haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
  :named haseqTm_refine_c429bf47b0e74912aa5669c5d831485a))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (i: Pulse.Lib.Core.iname)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.squash (c == Pulse.Lib.CancellableInvariant.Mkcinv i r)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_Rewrite
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): check_bind
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): check_assert
; @Pulse.Lib.CancellableInvariant.fst(78,2-78,71): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): check_assert
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Pulse.Lib.Core.iname)
       (HasType @x5 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x6 (Tm_refine_c429bf47b0e74912aa5669c5d831485a @x5 @x4 @x1)))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (i: Pulse.Lib.Core.iname)
;   (c: Pulse.Lib.CancellableInvariant.cinv).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): check_assert
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Pulse.Lib.Core.iname)
       (HasType @x5 Pulse.Lib.CancellableInvariant.cinv))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (i: Pulse.Lib.Core.iname).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(77,11-77,14): check_return
; @Pulse.Lib.CancellableInvariant.fst(77,11-77,14): Tm_Return
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(76,42-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): check_assert
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 Pulse.Lib.Core.iname))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(76,10-76,41): st
; @Pulse.Lib.CancellableInvariant.fst(76,10-76,41): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(75,25-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): check_assert
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit))
      ;; def=Pulse.Lib.CancellableInvariant.fst(76,10-76,23); use=Pulse.Lib.CancellableInvariant.fst(76,10-76,23)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(76,10-76,23); use=Pulse.Lib.CancellableInvariant.fst(76,10-76,23)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(76,10-76,23); use=Pulse.Lib.CancellableInvariant.fst(76,10-76,23)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit).
;   1.0R /. 2.0R >. 0.0R /\
;   Pulse.Lib.GhostReference.pts_to r true == Pulse.Lib.GhostReference.pts_to r true
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit))
      ;; def=Pulse.Lib.CancellableInvariant.fst(34,20-75,21); use=Pulse.Lib.CancellableInvariant.fst(34,20-75,21)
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
       ;; def=Pulse.Lib.CancellableInvariant.fst(34,20-75,21); use=Pulse.Lib.CancellableInvariant.fst(34,20-75,21)
       (or
        label_2
        ;; def=Pulse.Lib.CancellableInvariant.fst(34,20-75,21); use=Pulse.Lib.CancellableInvariant.fst(34,20-75,21)
        (=
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          Prims.bool
          @x1
          (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
          (BoxBool true))
         (Pulse.Lib.GhostReference.pts_to U_zero Prims.bool @x1 (BoxReal 0.5) (BoxBool true))))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.GhostReference.ref Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): check_assert
; @Pulse.Lib.CancellableInvariant.fst(75,2-75,24): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 11)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (r: Pulse.Lib.GhostReference.ref Prims.bool) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(74,2-74,12): st
; @Pulse.Lib.CancellableInvariant.fst(74,2-74,12): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(74,2-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool))
       (HasType @x2 Prims.unit))
      ;; def=Pulse.Lib.CancellableInvariant.fst(74,5-74,10); use=Pulse.Lib.CancellableInvariant.fst(74,5-74,10)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(74,5-74,10); use=Pulse.Lib.CancellableInvariant.fst(74,5-74,10)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(74,5-74,10); use=Pulse.Lib.CancellableInvariant.fst(74,5-74,10)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 12)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (r: Pulse.Lib.GhostReference.ref Prims.bool).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Rewrite
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(72,2-72,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero Prims.bool)))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 13)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(71,10-71,23): st
; @Pulse.Lib.CancellableInvariant.fst(71,10-71,23): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): check_tot_bind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_TotBind
; @Pulse.Lib.CancellableInvariant.fst(70,1-80,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.new_cancellable_invariant] (...)’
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
      ;; def=Pulse.Lib.CancellableInvariant.fst(71,13-71,18); use=Pulse.Lib.CancellableInvariant.fst(71,13-71,18)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(71,13-71,18); use=Pulse.Lib.CancellableInvariant.fst(71,13-71,18)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(71,13-71,18); use=Pulse.Lib.CancellableInvariant.fst(71,13-71,18)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.new_cancellable_invariant, 14)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b3: FStar.Ghost.erased Prims.bool).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(99,2-99,28): core_check_term_at_type
; @Pulse.Lib.CancellableInvariant.fst(99,2-99,28): st
; @Pulse.Lib.CancellableInvariant.fst(99,2-99,28): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): check_assert
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): check_assert
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-102,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.unpack_cinv_vp] (...)’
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
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 (FStar.Ghost.erased U_zero Prims.bool)))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.unpack_cinv_vp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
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
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b3: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b3 == true)).
;   (match _b3 with
;     | true -> v
;     | _ -> Pulse.Lib.Core.emp) ==
;   v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.unpack_cinv_vp] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x3)))
      ;; def=Pulse.Lib.CancellableInvariant.fst(100,26-100,27); use=Pulse.Lib.CancellableInvariant.fst(100,26-100,27)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(100,26-100,27); use=Pulse.Lib.CancellableInvariant.fst(100,26-100,27)
       (=
        (let ((@lb6 (FStar.Ghost.reveal U_zero Prims.bool @x3)))
         (ite (= @lb6 (BoxBool true)) @x1 (Pulse.Lib.Core.emp Dummy_value)))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.unpack_cinv_vp, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b3: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b3 == true))
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(102,2-102,21): check_return
; @Pulse.Lib.CancellableInvariant.fst(102,2-102,21): Tm_Return
; @Pulse.Lib.CancellableInvariant.fst(102,2-102,21): check_assert
; @Pulse.Lib.CancellableInvariant.fst(102,2-102,21): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(101,2-101,19): check_assert
; @Pulse.Lib.CancellableInvariant.fst(101,2-101,19): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): check_assert
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): check_assert
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-102,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.unpack_cinv_vp] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x3))
       (HasType @x6 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.unpack_cinv_vp, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b3: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b3 == true))
;   (__: Prims.unit).
;   Pulse.Lib.GhostReference.pts_to c.r _b3 == Pulse.Lib.GhostReference.pts_to c.r true
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.unpack_cinv_vp] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x3))
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-102,18); use=Pulse.Lib.CancellableInvariant.fst(84,19-102,18)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-102,18); use=Pulse.Lib.CancellableInvariant.fst(84,19-102,18)
       (=
        (Pulse.Lib.GhostReference.pts_to
         U_zero
         Prims.bool
         (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x2)
         (BoxReal 0.5)
         (FStar.Ghost.reveal U_zero Prims.bool @x3))
        (Pulse.Lib.GhostReference.pts_to
         U_zero
         Prims.bool
         (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x2)
         (BoxReal 0.5)
         (BoxBool true)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.unpack_cinv_vp, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(54,41-54,45); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b3: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b3 == true)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): Tm_Rewrite
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(100,2-100,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): check_assert
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): check_assert
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-102,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.unpack_cinv_vp] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x3)))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.unpack_cinv_vp, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b3: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): check_assert
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): check_assert
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-102,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.unpack_cinv_vp] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x4 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.unpack_cinv_vp, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b3: FStar.Ghost.erased Prims.bool).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(99,2-99,28): st
; @Pulse.Lib.CancellableInvariant.fst(99,2-99,28): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): check_bind
; @Pulse.Lib.CancellableInvariant.fst(99,2-102,21): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(98,2-98,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): check_assert
; @Pulse.Lib.CancellableInvariant.fst(97,2-97,47): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): check_assert
; @Pulse.Lib.CancellableInvariant.fst(96,2-96,29): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-102,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.unpack_cinv_vp] (...)’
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
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 (FStar.Ghost.erased U_zero Prims.bool)))
      ;; def=Pulse.Lib.CancellableInvariant.fst(99,5-99,24); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(99,5-99,24); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(99,5-99,24); use=Pulse.Lib.CancellableInvariant.fst(99,5-99,24)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.unpack_cinv_vp, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(95,2-95,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(94,2-94,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(94,2-102,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.unpack_cinv_vp] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.unpack_cinv_vp, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (c: Pulse.Lib.CancellableInvariant.cinv) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(117,2-117,20): check_return
; @Pulse.Lib.CancellableInvariant.fst(117,2-117,20): Tm_Return
; @Pulse.Lib.CancellableInvariant.fst(117,2-117,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(117,2-117,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(116,2-116,26): check_assert
; @Pulse.Lib.CancellableInvariant.fst(116,2-116,26): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(114,2-114,17): check_assert
; @Pulse.Lib.CancellableInvariant.fst(114,2-114,17): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(114,2-117,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.pack_cinv_vp] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.pack_cinv_vp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (c: Pulse.Lib.CancellableInvariant.cinv) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(116,2-116,26): check_assert
; @Pulse.Lib.CancellableInvariant.fst(116,2-116,26): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(114,2-114,17): check_assert
; @Pulse.Lib.CancellableInvariant.fst(114,2-114,17): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(114,2-117,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.pack_cinv_vp] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.pack_cinv_vp, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (c: Pulse.Lib.CancellableInvariant.cinv).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): Tm_Rewrite
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): check_bind
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): check_assert
; @Pulse.Lib.CancellableInvariant.fst(115,2-115,30): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(114,2-114,17): check_assert
; @Pulse.Lib.CancellableInvariant.fst(114,2-114,17): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(114,2-117,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.pack_cinv_vp] (...)’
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
      (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.CancellableInvariant.cinv))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.pack_cinv_vp, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fsti(69,10-70,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.CancellableInvariant.fsti(66,0-70,30): post_hint_typing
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.CancellableInvariant.active_timeless
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.active_timeless; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
      (HasType @x1 PulseCore.FractionalPermission.perm))
     ;; def=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33); use=Pulse.Lib.CancellableInvariant.fst(58,4-58,19)
     (Valid
      ;; def=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33); use=Pulse.Lib.CancellableInvariant.fst(58,4-58,19)
      (Pulse.Lib.Core.timeless (Pulse.Lib.CancellableInvariant.active @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.CancellableInvariant.active @x0 @x1)))
    :qid lemma_Pulse.Lib.CancellableInvariant.active_timeless))
  :named lemma_Pulse.Lib.CancellableInvariant.active_timeless))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (c: Pulse.Lib.CancellableInvariant.cinv) (x: Prims.unit).
;     (* - Could not prove post-condition *)
;     p /. 2.0R >. 0.0R /\
;     (forall (return_val: PulseCore.FractionalPermission.perm).
;         return_val == p /. 2.0R ==>
;         (forall (any_result: Pulse.Lib.Core.slprop).
;             Pulse.Lib.CancellableInvariant.active c (p /. 2.0R) == any_result ==> p /. 2.0R >. 0.0R)
;     )
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.CancellableInvariant.share’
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
   ;; def=Pulse.Lib.CancellableInvariant.fsti(66,0-70,30); use=Pulse.Lib.CancellableInvariant.fsti(66,0-70,30)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 PulseCore.FractionalPermission.perm)
      ;; def=Pulse.Lib.CancellableInvariant.fsti(67,13-70,16); use=Pulse.Lib.CancellableInvariant.fsti(67,13-70,16)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Pulse.Lib.CancellableInvariant.cinv) (HasType @x2 Prims.unit))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.CancellableInvariant.fsti(69,10-70,16)
         (and
          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(69,22-69,24)
          (or
           label_1
           ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(69,22-69,24)
           (Valid
            ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(69,22-69,24)
            (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0)) (BoxReal 0.0))))
          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.CancellableInvariant.fsti(69,10-70,16)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 PulseCore.FractionalPermission.perm)
              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.CancellableInvariant.fsti(69,10-70,16)
              (= @x3 (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0))))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.CancellableInvariant.fsti(69,10-70,16)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.CancellableInvariant.fsti(69,10-70,16)
                 (=
                  (Pulse.Lib.CancellableInvariant.active
                   @x1
                   (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0)))
                  @x4))
                ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(70,22-70,24)
                (or
                 label_2
                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(69,10-70,16)
                 (Valid
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(69,10-70,16)
                  (FStar.Real.op_Greater_Dot
                   (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(125,10-126,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.CancellableInvariant.fst(129,2-132,13): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.share] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm) (c: Pulse.Lib.CancellableInvariant.cinv).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(130,2-130,14): core_check_term_at_type
; @Pulse.Lib.CancellableInvariant.fst(130,2-130,14): st
; @Pulse.Lib.CancellableInvariant.fst(130,2-130,14): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): check_bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): check_bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(129,2-129,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(129,2-129,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(129,2-132,13): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.share] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.share, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(132,2-132,13): check_return
; @Pulse.Lib.CancellableInvariant.fst(132,2-132,13): Tm_Return
; @Pulse.Lib.CancellableInvariant.fst(132,2-132,13): check_assert
; @Pulse.Lib.CancellableInvariant.fst(132,2-132,13): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(131,2-131,13): check_assert
; @Pulse.Lib.CancellableInvariant.fst(131,2-131,13): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): check_bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): check_bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(129,2-129,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(129,2-129,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(129,2-132,13): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.share] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.share, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.FractionalPermission.perm) (c: Pulse.Lib.CancellableInvariant.cinv).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(130,2-130,14): st
; @Pulse.Lib.CancellableInvariant.fst(130,2-130,14): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): check_bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): check_bind
; @Pulse.Lib.CancellableInvariant.fst(130,2-132,13): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(129,2-129,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(129,2-129,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(129,2-132,13): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.share] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv))
      ;; def=Pulse.Lib.CancellableInvariant.fst(130,5-130,10); use=Pulse.Lib.CancellableInvariant.fst(130,5-130,10)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(130,5-130,10); use=Pulse.Lib.CancellableInvariant.fst(130,5-130,10)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(130,5-130,10); use=Pulse.Lib.CancellableInvariant.fst(130,5-130,10)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.share, 5)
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
; Encoding query formula : forall (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.unit).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fsti(77,11-77,17): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.CancellableInvariant.fsti(73,0-77,30): post_hint_typing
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.FractionalPermission.perm).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (p2: PulseCore.FractionalPermission.perm).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (c: Pulse.Lib.CancellableInvariant.cinv) (x: Prims.unit).
;       (* - Could not prove post-condition *) p1 +. p2 >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.CancellableInvariant.gather’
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
   ;; def=Pulse.Lib.CancellableInvariant.fsti(73,0-77,30); use=Pulse.Lib.CancellableInvariant.fsti(73,0-77,30)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 PulseCore.FractionalPermission.perm)
      ;; def=Pulse.Lib.CancellableInvariant.fsti(74,20-77,17); use=Pulse.Lib.CancellableInvariant.fsti(74,20-77,17)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.Lib.CancellableInvariant.fsti(74,20-77,17); use=Pulse.Lib.CancellableInvariant.fsti(74,20-77,17)
         (forall ((@x2 Term) (@x3 Term))
          (! (implies
            (and (HasType @x2 Pulse.Lib.CancellableInvariant.cinv) (HasType @x3 Prims.unit))
            ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(77,24-77,26)
            (or
             label_1
             ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(77,11-77,17)
             (Valid
              ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.CancellableInvariant.fsti(77,11-77,17)
              (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.unit).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(141,10-141,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.CancellableInvariant.fst(143,2-146,27): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.gather] (...)’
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.gather, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (c: Pulse.Lib.CancellableInvariant.cinv).
;   p1 /. 2.0R >. 0.0R /\ p2 /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(145,2-145,11): core_check_term_at_type
; @Pulse.Lib.CancellableInvariant.fst(145,2-145,49): st
; @Pulse.Lib.CancellableInvariant.fst(145,2-145,49): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(145,2-146,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(145,2-146,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(145,2-146,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(145,2-146,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(144,2-144,22): check_assert
; @Pulse.Lib.CancellableInvariant.fst(144,2-144,22): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(143,2-143,22): check_assert
; @Pulse.Lib.CancellableInvariant.fst(143,2-143,22): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(143,2-146,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.gather] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0)) (BoxReal 0.0))))
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_2
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0))))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.gather, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.unit)
;   (__: Prims.squash Prims.l_True).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(146,7-146,13): core_check_term
; check_slprop_with_core
; @Pulse.Lib.CancellableInvariant.fst(146,2-146,26): check_assert
; @Pulse.Lib.CancellableInvariant.fst(146,2-146,26): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(145,2-146,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(145,2-146,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(145,2-146,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(145,2-146,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(144,2-144,22): check_assert
; @Pulse.Lib.CancellableInvariant.fst(144,2-144,22): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(143,2-143,22): check_assert
; @Pulse.Lib.CancellableInvariant.fst(143,2-143,22): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(143,2-146,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.gather] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 Prims.unit)
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.gather, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (__: Prims.unit)
;   (__: Prims.squash Prims.l_True).
;   p1 /. 2.0R +. p2 /. 2.0R >. 0.0R /\
;   Pulse.Lib.GhostReference.pts_to c.r true == Pulse.Lib.GhostReference.pts_to c.r true
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.gather] (...)’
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
       (HasType @x0 PulseCore.FractionalPermission.perm)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x3 Prims.unit)
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-146,25); use=Pulse.Lib.CancellableInvariant.fst(54,17-146,25)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot
          (FStar.Real.op_Plus_Dot
           (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0))
           (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)))
          (BoxReal 0.0))))
       ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-146,25); use=Pulse.Lib.CancellableInvariant.fst(54,17-146,25)
       (or
        label_2
        ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-146,25); use=Pulse.Lib.CancellableInvariant.fst(54,17-146,25)
        (=
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          Prims.bool
          (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x2)
          (FStar.Real.op_Plus_Dot
           (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0))
           (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)))
          (BoxBool true))
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          Prims.bool
          (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x2)
          (FStar.Real.op_Slash_Dot (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal 2.0))
          (BoxBool true))))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.gather, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool).
;   1.0R /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(163,2-163,28): core_check_term_at_type
; @Pulse.Lib.CancellableInvariant.fst(163,2-163,28): st
; @Pulse.Lib.CancellableInvariant.fst(163,2-163,28): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool)))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true)).
;   (match _b2 with
;     | true -> v
;     | _ -> Pulse.Lib.Core.emp) ==
;   v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
      ;; def=Pulse.Lib.CancellableInvariant.fst(164,26-164,27); use=Pulse.Lib.CancellableInvariant.fst(164,26-164,27)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(164,26-164,27); use=Pulse.Lib.CancellableInvariant.fst(164,26-164,27)
       (=
        (let ((@lb5 (FStar.Ghost.reveal U_zero Prims.bool @x2)))
         (ite (= @lb5 (BoxBool true)) @x0 (Pulse.Lib.Core.emp Dummy_value)))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
(declare-fun Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
      (= @x2 (FStar.Ghost.hide U_zero Prims.bool (BoxBool true)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
    :qid refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; haseq for Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0))))
    :qid haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true)).
;   0.5R +. 1.0R /. 2.0R >. 0.0R /\
;   Pulse.Lib.GhostReference.pts_to c.r _b2 == Pulse.Lib.GhostReference.pts_to c.r _b2
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-166,12); use=Pulse.Lib.CancellableInvariant.fst(34,20-166,12)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot
          (FStar.Real.op_Plus_Dot
           (BoxReal 0.5)
           (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0)))
          (BoxReal 0.0))))
       ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-166,12); use=Pulse.Lib.CancellableInvariant.fst(34,20-166,12)
       (or
        label_2
        ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-166,12); use=Pulse.Lib.CancellableInvariant.fst(34,20-166,12)
        (=
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          Prims.bool
          (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x1)
          (FStar.Real.op_Plus_Dot
           (BoxReal 0.5)
           (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0)))
          (FStar.Ghost.reveal U_zero Prims.bool @x2))
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          Prims.bool
          (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x1)
          (BoxReal 1.0)
          (FStar.Ghost.reveal U_zero Prims.bool @x2))))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
(declare-fun Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
      (= @x2 (FStar.Ghost.hide U_zero Prims.bool (BoxBool true)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
    :qid refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; haseq for Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0))))
    :qid haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool) (__: Prims.unit) (__: Prims.squash (_b2 == true))
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (_b2 == true)) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.GhostReference.pts_to c.r false == Pulse.Lib.GhostReference.pts_to c.r false
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-171,27); use=Pulse.Lib.CancellableInvariant.fst(171,9-171,27)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(26,2-171,27); use=Pulse.Lib.CancellableInvariant.fst(171,9-171,27)
       (=
        (Pulse.Lib.GhostReference.pts_to
         U_zero
         Prims.bool
         (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x1)
         (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
         (BoxBool false))
        (Pulse.Lib.GhostReference.pts_to
         U_zero
         Prims.bool
         (Pulse.Lib.CancellableInvariant.__proj__Mkcinv__item__r @x1)
         (BoxReal 0.5)
         (BoxBool false)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
(declare-fun Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
      (= @x2 (FStar.Ghost.hide U_zero Prims.bool (BoxBool true)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
    :qid refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; haseq for Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0))))
    :qid haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool) (__: Prims.unit) (__: Prims.squash (_b2 == true))
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (_b2 == true)) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(171,2-171,28): st
; @Pulse.Lib.CancellableInvariant.fst(171,2-171,28): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(171,2-171,28): Tm_Return
; @Pulse.Lib.CancellableInvariant.fst(170,2-170,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(170,2-170,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(169,2-169,26): check_assert
; @Pulse.Lib.CancellableInvariant.fst(169,2-169,26): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): check_bind
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): check_assert
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.Core.fsti(750,17-750,27); use=Pulse.Lib.CancellableInvariant.fst(171,2-171,7)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(750,17-750,27); use=Pulse.Lib.CancellableInvariant.fst(171,2-171,7)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(750,17-750,27); use=Pulse.Lib.CancellableInvariant.fst(171,2-171,7)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
(declare-fun Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
      (= @x2 (FStar.Ghost.hide U_zero Prims.bool (BoxBool true)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
    :qid refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; haseq for Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0))))
    :qid haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool) (__: Prims.unit) (__: Prims.squash (_b2 == true))
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (_b2 == true)) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(169,2-169,26): check_assert
; @Pulse.Lib.CancellableInvariant.fst(169,2-169,26): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): check_bind
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): check_assert
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
(declare-fun Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
      (= @x2 (FStar.Ghost.hide U_zero Prims.bool (BoxBool true)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
    :qid refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; haseq for Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0))))
    :qid haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool) (__: Prims.unit) (__: Prims.squash (_b2 == true))
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (_b2 == true)) (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): Tm_Rewrite
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): check_bind
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): check_assert
; @Pulse.Lib.CancellableInvariant.fst(168,2-168,35): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
(declare-fun Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
      (= @x2 (FStar.Ghost.hide U_zero Prims.bool (BoxBool true)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
    :qid refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; haseq for Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0))))
    :qid haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true))
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(167,2-167,14): st
; @Pulse.Lib.CancellableInvariant.fst(167,2-167,14): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(167,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.CancellableInvariant.fst(167,5-167,10); use=Pulse.Lib.CancellableInvariant.fst(167,5-167,10)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(167,5-167,10); use=Pulse.Lib.CancellableInvariant.fst(167,5-167,10)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(167,5-167,10); use=Pulse.Lib.CancellableInvariant.fst(167,5-167,10)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
(declare-fun Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_kinding_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
      (= @x2 (FStar.Ghost.hide U_zero Prims.bool (BoxBool true)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
    :qid refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named refinement_interpretation_Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; haseq for Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-165,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x0))))
    :qid haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
  :named haseqTm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(166,6-166,18): st
; @Pulse.Lib.CancellableInvariant.fst(166,6-166,18): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(166,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_8f10b1dcb16f9aee221ffe1ef1ca8cd9 @x2)))
      ;; def=Pulse.Lib.CancellableInvariant.fst(166,10-166,12); use=Pulse.Lib.CancellableInvariant.fst(166,10-166,12)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(166,10-166,12); use=Pulse.Lib.CancellableInvariant.fst(166,10-166,12)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(166,10-166,12); use=Pulse.Lib.CancellableInvariant.fst(166,10-166,12)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true))
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(165,2-165,15): st
; @Pulse.Lib.CancellableInvariant.fst(165,2-165,15): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(165,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.CancellableInvariant.fst(165,5-165,11); use=Pulse.Lib.CancellableInvariant.fst(165,5-165,11)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(165,5-165,11); use=Pulse.Lib.CancellableInvariant.fst(165,5-165,11)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(165,5-165,11); use=Pulse.Lib.CancellableInvariant.fst(165,5-165,11)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 11)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a0c3fc033a116e390905fbe8f817bf5f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_kinding_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
      (= (FStar.Ghost.reveal U_zero Prims.bool @x2) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
    :qid refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named refinement_interpretation_Tm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; haseq for Tm_refine_a0c3fc033a116e390905fbe8f817bf5f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fst(26,11-54,45); use=Pulse.Lib.CancellableInvariant.fst(34,20-163,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x0))))
    :qid haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
  :named haseqTm_refine_a0c3fc033a116e390905fbe8f817bf5f))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit)
;   (__: Prims.squash (_b2 == true)).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Rewrite
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): check_assert
; @Pulse.Lib.CancellableInvariant.fst(164,2-164,27): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a0c3fc033a116e390905fbe8f817bf5f @x2)))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 12)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool))
       (HasType @x3 Prims.unit))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 13)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (_b2: FStar.Ghost.erased Prims.bool).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(163,2-163,28): st
; @Pulse.Lib.CancellableInvariant.fst(163,2-163,28): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): check_bind
; @Pulse.Lib.CancellableInvariant.fst(163,2-171,28): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): check_assert
; @Pulse.Lib.CancellableInvariant.fst(162,2-162,15): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): check_assert
; @Pulse.Lib.CancellableInvariant.fst(161,2-161,55): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.bool)))
      ;; def=Pulse.Lib.CancellableInvariant.fst(163,5-163,24); use=Pulse.Lib.CancellableInvariant.fst(163,5-163,24)
      (or
       label_1
       ;; def=Pulse.Lib.CancellableInvariant.fst(163,5-163,24); use=Pulse.Lib.CancellableInvariant.fst(163,5-163,24)
       (Valid
        ;; def=Pulse.Lib.CancellableInvariant.fst(163,5-163,24); use=Pulse.Lib.CancellableInvariant.fst(163,5-163,24)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 14)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (c: Pulse.Lib.CancellableInvariant.cinv).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames Pulse.Lib.Core.emp_inames
; Context: While encoding a query
; @dummy(0,0-0,0): mk_bind
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): check_assert
; @Pulse.Lib.CancellableInvariant.fst(160,2-160,20): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): check_assert
; @Pulse.Lib.CancellableInvariant.fst(159,2-159,16): Tm_ProofHintWithBinders
; @Pulse.Lib.CancellableInvariant.fst(159,2-171,28): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel_] (...)’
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
      (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.CancellableInvariant.cinv))
      (or
       label_1
       (Valid
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.emp_inames Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel_, 15)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.elift2 (Universe Universe Universe Term Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.mem_iname (Term Term) Term)
(declare-fun Pulse.Lib.Core.mem_inv (Term Term) Term)
(declare-fun Tm_abs_d9c46c7c0075d5728f3a77d6608ed134 () Term)
; e: FStar.GhostSet.set iname -> i: iname -> Prims.GTot Prims.bool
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
; kinding_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62
;;; Fact-ids: Name FStar.Ghost.elift2; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(90,13-90,20); use=FStar.Ghost.fsti(90,33-90,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_type (U_max (U_max @u3 @u5) @u4)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x0 @x1 @x2 @u3 @u4 @u5)
       (Tm_type (U_max (U_max @u3 @u5) @u4))))
    :qid kinding_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
  :named kinding_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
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
; typing_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134
;;; Fact-ids: Name Pulse.Lib.Core.mem_iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Tm_abs_d9c46c7c0075d5728f3a77d6608ed134 Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e)
  :named typing_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 (Term Term) Term)
; typing_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,52-68,63); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x0 @x1))
    :qid typing_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8))
  :named typing_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8))
; interpretation_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,52-68,63); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star @x1 (Pulse.Lib.CancellableInvariant.cinv_vp @x2 @x1)))
    :pattern ((ApplyTT (Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8))
  :named interpretation_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8))
; _: unit   -> ghost fn        requires active c 1.0R ** cinv_vp c v        ensures v ** cinv_vp c v
(declare-fun Tm_arrow_3c273fcc904ac90043facff3b62551ab (Term Term) Term)
; kinding_Tm_arrow_3c273fcc904ac90043facff3b62551ab
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,8-68,25); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
  :named kinding_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,8-68,25); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x2 @x3)))
    :qid Pulse.Lib.CancellableInvariant_pre_typing_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
  :named Pulse.Lib.CancellableInvariant_pre_typing_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
; interpretation_Tm_arrow_3c273fcc904ac90043facff3b62551ab
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,8-68,25); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x1 @x2))
     (and
      ;; def=Pulse.Lib.Inv.fsti(68,8-68,25); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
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
            (Pulse.Lib.CancellableInvariant.active @x1 (BoxReal 1.0))
            (Pulse.Lib.CancellableInvariant.cinv_vp @x1 @x2))
           (Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x2 @x1))))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_3c273fcc904ac90043facff3b62551ab.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x1 @x2)))
    :qid Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
  :named Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
; __: unit -> _: unit   -> ghost fn        requires active c 1.0R ** cinv_vp c v        ensures v ** cinv_vp c v
(declare-fun Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c (Term Term) Term)
; kinding_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
  :named kinding_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x2 @x3)))
    :qid Pulse.Lib.CancellableInvariant_pre_typing_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
  :named Pulse.Lib.CancellableInvariant_pre_typing_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
; interpretation_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x1 @x2))
     (and
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x1 @x2)))
    :qid Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
  :named Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (k:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires
;              Pulse.Lib.CancellableInvariant.active c 1.0R **
;              Pulse.Lib.CancellableInvariant.cinv_vp c v
;            ensures v ** Pulse.Lib.CancellableInvariant.cinv_vp c v)).
;   Prims.op_Negation (Pulse.Lib.Core.mem_inv Pulse.Lib.Core.emp_inames
;         (Pulse.Lib.CancellableInvariant.iname_of c))
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): core_check_term_at_type
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): st
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x1 @x0)))
      (or
       label_1
       (not
        (BoxBool_proj_0
         (Pulse.Lib.Core.mem_inv
          (Pulse.Lib.Core.emp_inames Dummy_value)
          (Pulse.Lib.CancellableInvariant.iname_of @x1))))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.singleton (Universe Term Term) Term)
(declare-fun FStar.GhostSet.union (Universe Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Pulse.Lib.Core.add_inv (Term Term) Term)
(declare-fun Pulse.Lib.Core.single (Term) Term)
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
; Equation for Pulse.Lib.Core.single
;;; Fact-ids: Name Pulse.Lib.Core.single; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(196,4-196,10); use=Pulse.Lib.Core.fsti(196,4-196,10)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Core.single @x0) (FStar.GhostSet.singleton U_zero Pulse.Lib.Core.iname @x0))
    :pattern ((Pulse.Lib.Core.single @x0))
    :qid equation_Pulse.Lib.Core.single))
  :named equation_Pulse.Lib.Core.single))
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
; Lemma: Pulse.Lib.Core.add_already_there
;;; Fact-ids: Name Pulse.Lib.Core.add_already_there; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.iname)
      (HasType @x1 Pulse.Lib.Core.inames)
      ;; def=Pulse.Lib.Core.fsti(206,20-206,37); use=Pulse.Lib.Core.fsti(206,20-206,37)
      (BoxBool_proj_0 (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x0 @x1)))
     ;; def=Pulse.Lib.Core.fsti(207,19-207,37); use=Pulse.Lib.Core.fsti(207,19-207,37)
     (= (Pulse.Lib.Core.add_inv @x1 @x0) @x1))
    :pattern ((Pulse.Lib.Core.add_inv @x1 @x0))
    :qid lemma_Pulse.Lib.Core.add_already_there))
  :named lemma_Pulse.Lib.Core.add_already_there))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 (Term Term) Term)
; typing_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,52-68,63); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x0 @x1))
    :qid typing_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8))
  :named typing_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8))
; interpretation_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,52-68,63); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x1 @x2) @x0)
     (Pulse.Lib.Core.op_Star_Star @x1 (Pulse.Lib.CancellableInvariant.cinv_vp @x2 @x1)))
    :pattern ((ApplyTT (Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8))
  :named interpretation_Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8))
; _: unit   -> ghost fn        requires active c 1.0R ** cinv_vp c v        ensures v ** cinv_vp c v
(declare-fun Tm_arrow_3c273fcc904ac90043facff3b62551ab (Term Term) Term)
; kinding_Tm_arrow_3c273fcc904ac90043facff3b62551ab
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,8-68,25); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
  :named kinding_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,8-68,25); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x2 @x3)))
    :qid Pulse.Lib.CancellableInvariant_pre_typing_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
  :named Pulse.Lib.CancellableInvariant_pre_typing_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
; interpretation_Tm_arrow_3c273fcc904ac90043facff3b62551ab
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(68,8-68,25); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x1 @x2))
     (and
      ;; def=Pulse.Lib.Inv.fsti(68,8-68,25); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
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
            (Pulse.Lib.CancellableInvariant.active @x1 (BoxReal 1.0))
            (Pulse.Lib.CancellableInvariant.cinv_vp @x1 @x2))
           (Tm_abs_05ddbf1e062c60f708f3ee9d3ed7d2f8 @x2 @x1))))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_3c273fcc904ac90043facff3b62551ab.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x1 @x2)))
    :qid Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
  :named Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_3c273fcc904ac90043facff3b62551ab))
; __: unit -> _: unit   -> ghost fn        requires active c 1.0R ** cinv_vp c v        ensures v ** cinv_vp c v
(declare-fun Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c (Term Term) Term)
; kinding_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
  :named kinding_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x2 @x3)))
    :qid Pulse.Lib.CancellableInvariant_pre_typing_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
  :named Pulse.Lib.CancellableInvariant_pre_typing_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
; interpretation_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x1 @x2))
     (and
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_3c273fcc904ac90043facff3b62551ab @x1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x1 @x2)))
    :qid Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
  :named Pulse.Lib.CancellableInvariant_interpretation_Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (c: Pulse.Lib.CancellableInvariant.cinv)
;   (k:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires
;              Pulse.Lib.CancellableInvariant.active c 1.0R **
;              Pulse.Lib.CancellableInvariant.cinv_vp c v
;            ensures v ** Pulse.Lib.CancellableInvariant.cinv_vp c v)).
;   Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.add_inv Pulse.Lib.Core.emp_inames
;         (Pulse.Lib.CancellableInvariant.iname_of c))
;     (Pulse.Lib.Core.add_inv Pulse.Lib.Core.emp_inames (Pulse.Lib.CancellableInvariant.iname_of c))
; Context: While encoding a query
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): st
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): Tm_ST
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): check_bind
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): Tm_Bind
; @Pulse.Lib.CancellableInvariant.fst(184,2-187,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.CancellableInvariant.cancel] (...)’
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
       (HasType @x1 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x2 (Tm_arrow_2f0db2c7a36d8e19cae8a04facf2208c @x1 @x0)))
      ;; def=Pulse.Lib.Inv.fsti(69,8-69,15); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
      (or
       label_1
       ;; def=Pulse.Lib.Inv.fsti(69,8-69,15); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
       (Valid
        ;; def=Pulse.Lib.Inv.fsti(69,8-69,15); use=Pulse.Lib.CancellableInvariant.fst(184,2-184,19)
        (Pulse.Lib.Core.inames_subset
         (Pulse.Lib.Core.add_inv
          (Pulse.Lib.Core.emp_inames Dummy_value)
          (Pulse.Lib.CancellableInvariant.iname_of @x1))
         (Pulse.Lib.Core.add_inv
          (Pulse.Lib.Core.emp_inames Dummy_value)
          (Pulse.Lib.CancellableInvariant.iname_of @x1))))))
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

; QUERY ID: (Pulse.Lib.CancellableInvariant.cancel, 2)
; STATUS: unsat
