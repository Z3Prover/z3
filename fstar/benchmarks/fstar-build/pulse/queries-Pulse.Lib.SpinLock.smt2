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
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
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
(declare-fun Pulse.Lib.Loc.process_of (Term) Term)
(declare-fun Pulse.Lib.Loc.process_of@tok () Term)
(declare-fun Pulse.Lib.Send.is_send (Term) Term)
(declare-fun Pulse.Lib.Send.is_send_across (Term Term Term) Term)
(declare-fun Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 (Term Term) Term)
; _: Pulse.Lib.Loc.loc_id -> b
(declare-fun Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e (Term) Term)
; _: loc_id -> loc_id
(declare-fun Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62 () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; l: Pulse.Lib.Loc.loc_id -> l': Pulse.Lib.Loc.loc_id{g l == g l'}   -> ghost fn        requires Pulse.Lib.Core.on l p        ensures Pulse.Lib.Core.on l' p
(declare-fun Tm_arrow_98df6b662e2a6f23d0631625934df29a (Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (= (Prims.pow2 @x0) (Prims.pow2.fuel_instrumented MaxFuel @x0))
    :pattern ((Prims.pow2 @x0))
    :qid @fuel_correspondence_Prims.pow2.fuel_instrumented))
  :named @fuel_correspondence_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Send.is_send; Namespace Pulse.Lib.Send
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Loc.process_of@tok))
  :named @kick_partial_app_b3742536a795040da18ba7fd36b7390d))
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
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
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
; Equation for FStar.UInt.fits
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.UInt.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.UInt.max_int @x1))))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid equation_FStar.UInt.fits))
  :named equation_FStar.UInt.fits))
; Equation for FStar.UInt.max_int
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.max_int @x0) (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))
    :pattern ((FStar.UInt.max_int @x0))
    :qid equation_FStar.UInt.max_int))
  :named equation_FStar.UInt.max_int))
; Equation for FStar.UInt.min_int
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.min_int @x0) (BoxInt 0))
    :pattern ((FStar.UInt.min_int @x0))
    :qid equation_FStar.UInt.min_int))
  :named equation_FStar.UInt.min_int))
; Equation for FStar.UInt.size
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.size @x0 @x1) (Prims.b2t (FStar.UInt.fits @x0 @x1)))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid equation_FStar.UInt.size))
  :named equation_FStar.UInt.size))
; Equation for FStar.UInt.uint_t
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.uint_t @x0) (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid equation_FStar.UInt.uint_t))
  :named equation_FStar.UInt.uint_t))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
; Equation for fuel-instrumented recursive function: Prims.pow2
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.nat)
     (=
      (Prims.pow2.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (= @lb2 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         (BoxInt 2)
         (Prims.pow2.fuel_instrumented @u0 (Prims.op_Subtraction @x1 (BoxInt 1))))))))
    :weight 0
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Prims.pow2.fuel_instrumented))
  :named equation_with_fuel_Prims.pow2.fuel_instrumented))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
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
; haseq for Tm_refine_0ea1fba779ad5718e28476faeef94d56
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0))))
    :qid haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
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
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
; haseq for Tm_refine_f13070840248fced9d9d60d77bdae3ec
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))))
    :qid haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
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
; kinding_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62 (Tm_type U_zero))
  :named kinding_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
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
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fsti(35,12-35,49)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
; Lemma: FStar.UInt32.uv_inv
;;; Fact-ids: Name FStar.UInt32.uv_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     ;; def=FStar.UInt32.fsti(63,11-63,33); use=FStar.UInt32.fsti(63,11-63,33)
     (= (FStar.UInt32.uint_to_t (FStar.UInt32.v @x0)) @x0))
    :pattern ((FStar.UInt32.v @x0))
    :qid lemma_FStar.UInt32.uv_inv))
  :named lemma_FStar.UInt32.uv_inv))
; Lemma: FStar.UInt32.vu_inv
;;; Fact-ids: Name FStar.UInt32.vu_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     ;; def=FStar.UInt32.fsti(68,11-68,33); use=FStar.UInt32.fsti(68,11-68,33)
     (= (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid lemma_FStar.UInt32.vu_inv))
  :named lemma_FStar.UInt32.vu_inv))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.UInt32.fsti(59,21-59,28)
      (= (FStar.UInt32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2)))
    :qid refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (Valid
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (FStar.UInt.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2)))
    :qid refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Loc.process_of@tok @x0) (Pulse.Lib.Loc.process_of @x0))
    :pattern ((ApplyTT Pulse.Lib.Loc.process_of@tok @x0))
    :qid token_correspondence_Pulse.Lib.Loc.process_of))
  :named token_correspondence_Pulse.Lib.Loc.process_of))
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
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid typing_FStar.UInt.fits))
  :named typing_FStar.UInt.fits))
; free var typing
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.max_int @x0) Prims.int))
    :pattern ((FStar.UInt.max_int @x0))
    :qid typing_FStar.UInt.max_int))
  :named typing_FStar.UInt.max_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.min_int @x0) Prims.int))
    :pattern ((FStar.UInt.min_int @x0))
    :qid typing_FStar.UInt.min_int))
  :named typing_FStar.UInt.min_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.size @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid typing_FStar.UInt.size))
  :named typing_FStar.UInt.size))
; free var typing
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt32.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt32.t @u0))
    :qid typing_FStar.UInt32.t))
  :named typing_FStar.UInt32.t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     (HasType (FStar.UInt32.uint_to_t @x0) (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid typing_FStar.UInt32.uint_to_t))
  :named typing_FStar.UInt32.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.v; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(51,4-51,5); use=FStar.UInt32.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     (HasType (FStar.UInt32.v @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt32.v @x0))
    :qid typing_FStar.UInt32.v))
  :named typing_FStar.UInt32.v))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Star @x0 @x1) Prims.int))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid typing_Prims.op_Star))
  :named typing_Prims.op_Star))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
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
(declare-fun Tm_refine_9c506cf0c3c802ea432a612dbb14622d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
      (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2)))
    :qid refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; haseq for Tm_refine_9c506cf0c3c802ea432a612dbb14622d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0))))
    :qid haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))

; Encoding query formula : forall (i: FStar.UInt32.t) (v: Pulse.Lib.Core.slprop) (inst: Pulse.Lib.Send.is_send v).
;   (* - Could not prove post-condition *)
;   forall (k:
;     Prims.pure_post (Pulse.Lib.Send.is_send (match i = (0ul <: FStar.UInt32.t) with
;             | true -> v
;             | _ -> Pulse.Lib.Core.emp))).
;     (forall (x:
;         Pulse.Lib.Send.is_send (match i = (0ul <: FStar.UInt32.t) with
;             | true -> v
;             | _ -> Pulse.Lib.Core.emp)).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (i = (0ul <: FStar.UInt32.t) == true ==>
;       (forall (l: Pulse.Lib.Loc.loc_id)
;           (l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l'}).
;           v ==
;           (match i = (0ul <: FStar.UInt32.t) with
;             | true -> v
;             | _ -> Pulse.Lib.Core.emp) /\
;           (forall (_: Prims.unit).
;               v ==
;               (match i = (0ul <: FStar.UInt32.t) with
;                 | true -> v
;                 | _ -> Pulse.Lib.Core.emp)))) /\
;     (~(i = (0ul <: FStar.UInt32.t) = true) ==>
;       (forall (b: Prims.bool).
;           i = (0ul <: FStar.UInt32.t) == b ==>
;           (forall (l: Pulse.Lib.Loc.loc_id)
;               (l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l'}).
;               Pulse.Lib.Core.emp ==
;               (match i = (0ul <: FStar.UInt32.t) with
;                 | true -> v
;                 | _ -> Pulse.Lib.Core.emp) /\
;               (forall (_: Prims.unit).
;                   Pulse.Lib.Core.emp ==
;                   (match i = (0ul <: FStar.UInt32.t) with
;                     | true -> v
;                     | _ -> Pulse.Lib.Core.emp)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_send_if’
(push) ;; push{0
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
       (HasType @x0 (FStar.UInt32.t Dummy_value))
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 (Pulse.Lib.Send.is_send @x1)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (Prims.pure_post
            (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
            (Pulse.Lib.Send.is_send
             (let
               ((@lb4
                 (Prims.op_Equality
                  (FStar.UInt32.t Dummy_value)
                  @x0
                  (FStar.UInt32.uint_to_t (BoxInt 0)))))
              (ite (= @lb4 (BoxBool true)) @x1 (Pulse.Lib.Core.emp Dummy_value))))))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.SpinLock.fst(36,2-36,49)
          (forall ((@x4 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(36,2-36,49)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(36,2-36,49)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.SpinLock.fst(36,2-36,49)
         (and
          (implies
           ;; def=Pulse.Lib.SpinLock.fst(36,5-36,12); use=Pulse.Lib.SpinLock.fst(36,5-36,12)
           (=
            (Prims.op_Equality (FStar.UInt32.t Dummy_value) @x0 (FStar.UInt32.uint_to_t (BoxInt 0)))
            (BoxBool true))
           ;; def=Pulse.Lib.SpinLock.fst(36,18-36,22); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
           (forall ((@x4 Term) (@x5 Term))
            (! (implies
              (and
               (HasType @x4 Pulse.Lib.Loc.loc_id)
               (HasType @x5 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x4)))
              ;; def=Pulse.Lib.SpinLock.fst(36,18-36,22); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
              (and
               ;; def=Pulse.Lib.SpinLock.fst(35,32-35,103); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
               (or
                label_1
                ;; def=Pulse.Lib.SpinLock.fst(35,32-35,103); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
                (=
                 @x1
                 (let
                   ((@lb6
                     (Prims.op_Equality
                      (FStar.UInt32.t Dummy_value)
                      @x0
                      (FStar.UInt32.uint_to_t (BoxInt 0)))))
                  (ite (= @lb6 (BoxBool true)) @x1 (Pulse.Lib.Core.emp Dummy_value)))))
               ;; def=Pulse.Lib.SpinLock.fst(36,18-36,22); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 Prims.unit)
                  ;; def=Pulse.Lib.SpinLock.fst(35,32-35,103); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
                  (or
                   label_2
                   ;; def=Pulse.Lib.SpinLock.fst(35,32-35,103); use=Pulse.Lib.SpinLock.fst(36,18-36,22)
                   (=
                    @x1
                    (let
                      ((@lb7
                        (Prims.op_Equality
                         (FStar.UInt32.t Dummy_value)
                         @x0
                         (FStar.UInt32.uint_to_t (BoxInt 0)))))
                     (ite (= @lb7 (BoxBool true)) @x1 (Pulse.Lib.Core.emp Dummy_value))))))
                 :qid @query.4))))
             :qid @query.3)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.SpinLock.fst(36,2-36,49)
           (not
            ;; def=Pulse.Lib.SpinLock.fst(36,5-36,12); use=Pulse.Lib.SpinLock.fst(36,5-36,12)
            (=
             (Prims.op_Equality (FStar.UInt32.t Dummy_value) @x0 (FStar.UInt32.uint_to_t (BoxInt 0)))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.SpinLock.fst(36,2-36,49)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.bool)
               ;; def=Pulse.Lib.SpinLock.fst(36,5-36,49); use=Pulse.Lib.SpinLock.fst(36,5-36,49)
               (=
                (Prims.op_Equality
                 (FStar.UInt32.t Dummy_value)
                 @x0
                 (FStar.UInt32.uint_to_t (BoxInt 0)))
                @x4))
              ;; def=Pulse.Lib.SpinLock.fst(36,28-36,49); use=Pulse.Lib.SpinLock.fst(36,28-36,49)
              (forall ((@x5 Term) (@x6 Term))
               (! (implies
                 (and
                  (HasType @x5 Pulse.Lib.Loc.loc_id)
                  (HasType @x6 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x5)))
                 ;; def=Pulse.Lib.SpinLock.fst(36,28-36,49); use=Pulse.Lib.SpinLock.fst(36,28-36,49)
                 (and
                  ;; def=Pulse.Lib.SpinLock.fst(35,75-36,49); use=Pulse.Lib.SpinLock.fst(36,28-36,49)
                  (or
                   label_3
                   ;; def=Pulse.Lib.SpinLock.fst(35,75-36,49); use=Pulse.Lib.SpinLock.fst(36,28-36,49)
                   (=
                    (Pulse.Lib.Core.emp Dummy_value)
                    (let
                      ((@lb7
                        (Prims.op_Equality
                         (FStar.UInt32.t Dummy_value)
                         @x0
                         (FStar.UInt32.uint_to_t (BoxInt 0)))))
                     (ite (= @lb7 (BoxBool true)) @x1 (Pulse.Lib.Core.emp Dummy_value)))))
                  ;; def=Pulse.Lib.SpinLock.fst(36,28-36,49); use=Pulse.Lib.SpinLock.fst(36,28-36,49)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 Prims.unit)
                     ;; def=Pulse.Lib.SpinLock.fst(35,75-36,49); use=Pulse.Lib.SpinLock.fst(36,28-36,49)
                     (or
                      label_4
                      ;; def=Pulse.Lib.SpinLock.fst(35,75-36,49); use=Pulse.Lib.SpinLock.fst(36,28-36,49)
                      (=
                       (Pulse.Lib.Core.emp Dummy_value)
                       (let
                         ((@lb8
                           (Prims.op_Equality
                            (FStar.UInt32.t Dummy_value)
                            @x0
                            (FStar.UInt32.uint_to_t (BoxInt 0)))))
                        (ite (= @lb8 (BoxBool true)) @x1 (Pulse.Lib.Core.emp Dummy_value))))))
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

; QUERY ID: (Pulse.Lib.SpinLock.is_send_if, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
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
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Pulse.Lib.GhostReference.has_pts_to_ref (Universe Term) Term)
(declare-fun Pulse.Lib.GhostReference.pts_to (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.GhostReference.ref (Universe Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 (Universe Universe Term) Term)
(declare-fun Tm_abs_7149018e87410ba489cccc83b2d3ee99 (Universe Term) Term)
(declare-fun Tm_abs_7eb2b5766621a6df8e3984d4b9b44354 (Term Term Term Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 (Universe Universe Term Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 (Universe Universe) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_52192ccf60b005b8beaea0609420ebda (Term Term Universe Universe) Term)
; [@@@ Pulse.Lib.Core.mkey]b: box a -> v: a -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_7670bae0352c407d829ca9817ff9c8db () Term)
; r: ref a -> v: a -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 (Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_9951c26a48dd045e26a4fece2070cb89 (Universe Universe Term) Term)
; p: perm -> slprop
(declare-fun Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31 () Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c41dce418778d7fc66e83f72373dc1fd (Universe Universe Term) Term)
; projectee: has_pts_to p r -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 (Universe Universe) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c96d1222240cb642cd6be6c3fe727663 (Term Term Universe Universe) Term)
; _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_e725f15dd8917c70926d02c810bc8038 (Term Universe) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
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
; interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,39-16,43); use=Pulse.Lib.SpinLock.fst(29,2-29,9)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
     (and
      ;; def=Pulse.Class.PtsTo.fst(16,39-16,43); use=Pulse.Lib.SpinLock.fst(29,2-29,9)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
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
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; interpretation_Tm_abs_7eb2b5766621a6df8e3984d4b9b44354
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_7eb2b5766621a6df8e3984d4b9b44354 @x1 @x2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
            (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
           (FStar.UInt32.t Dummy_value))
          (Pulse.Lib.Box.has_pts_to_box (FStar.UInt32.t Dummy_value)))
         @x1)
        (BoxReal 1.0))
       @x2)
      (Pulse.Lib.Core.op_Star_Star
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
             (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
            (FStar.UInt32.t Dummy_value))
           (Pulse.Lib.GhostReference.has_pts_to_ref U_zero (FStar.UInt32.t Dummy_value)))
          @x3)
         @x0)
        @x2)
       (Pulse.Lib.Core.op_Star_Star
        (let
          ((@lb5
            (Prims.op_Equality (FStar.UInt32.t Dummy_value) @x2 (FStar.UInt32.uint_to_t (BoxInt 0)))))
         (ite (= @lb5 (BoxBool true)) @x4 (Pulse.Lib.Core.emp Dummy_value)))
        (Pulse.Lib.Core.pure
         (Prims.l_and
          (Prims.l_imp
           (Prims.eq2 U_zero (FStar.UInt32.t Dummy_value) @x2 (FStar.UInt32.uint_to_t (BoxInt 0)))
           (Prims.eq2 U_zero FStar.Real.real @x0 (BoxReal 1.0)))
          (Prims.l_imp
           (Prims.l_not
            (Prims.eq2 U_zero (FStar.UInt32.t Dummy_value) @x2 (FStar.UInt32.uint_to_t (BoxInt 0))))
           (Prims.eq2 U_zero FStar.Real.real @x0 (BoxReal 0.5)))))))))
    :pattern ((ApplyTT (Tm_abs_7eb2b5766621a6df8e3984d4b9b44354 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_7eb2b5766621a6df8e3984d4b9b44354))
  :named interpretation_Tm_abs_7eb2b5766621a6df8e3984d4b9b44354))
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
; kinding_Tm_arrow_7670bae0352c407d829ca9817ff9c8db
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! (HasType
   Tm_arrow_7670bae0352c407d829ca9817ff9c8db
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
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
; kinding_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! (HasType
   Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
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
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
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
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.l_not @x0) Prims.prop))
    :pattern ((Prims.l_not @x0))
    :qid typing_Prims.l_not))
  :named typing_Prims.l_not))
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
; typing_Tm_abs_7eb2b5766621a6df8e3984d4b9b44354
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7eb2b5766621a6df8e3984d4b9b44354 @x0 @x1 @x2 @x3)
     Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
    :pattern ((Tm_abs_7eb2b5766621a6df8e3984d4b9b44354 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_7eb2b5766621a6df8e3984d4b9b44354))
  :named typing_Tm_abs_7eb2b5766621a6df8e3984d4b9b44354))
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
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
(declare-fun label_11 () Bool)
(declare-fun label_10 () Bool)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (gr: Pulse.Lib.GhostReference.ref FStar.UInt32.t)
;   (v: Pulse.Lib.Core.slprop)
;   (_: Pulse.Lib.Send.is_send v).
;   (* - Could not prove post-condition *)
;   forall (x: FStar.UInt32.t).
;     (* - Could not prove post-condition *)
;     (forall (p: PulseCore.FractionalPermission.perm).
;         (* - Could not prove post-condition *)
;         FStar.UInt.size 0 32 /\
;         (forall (any_result: Prims.bool).
;             x = (0ul <: FStar.UInt32.t) == any_result ==>
;             (forall (k: Prims.pure_post Pulse.Lib.Core.slprop).
;                 (forall (x: Pulse.Lib.Core.slprop). {:pattern Prims.guard_free (k x)}
;                     ((match x = (0ul <: FStar.UInt32.t) with
;                         | true -> v
;                         | _ -> Pulse.Lib.Core.emp) ==
;                       x ==>
;                       FStar.UInt.size 0 32 /\
;                       ((x == (0ul <: FStar.UInt32.t) ==> p == 1.0R) ==> FStar.UInt.size 0 32)) ==>
;                     k x) ==>
;                 (x = (0ul <: FStar.UInt32.t) == true ==>
;                   (forall (any_result: Pulse.Lib.Core.slprop). k any_result)) /\
;                 (~(x = (0ul <: FStar.UInt32.t) = true) ==>
;                   (forall (b: Prims.bool).
;                       x = (0ul <: FStar.UInt32.t) == b ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop). k any_result)))))) /\
;     (forall (any_result: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop)).
;         (fun p ->
;             Pulse.Class.PtsTo.pts_to r x **
;             Pulse.Class.PtsTo.pts_to gr x **
;             (match x = (0ul <: FStar.UInt32.t) with
;               | true -> v
;               | _ -> Pulse.Lib.Core.emp) **
;             Pulse.Lib.Core.pure ((x == (0ul <: FStar.UInt32.t) ==> p == 1.0R) /\
;                 (~(x == (0ul <: FStar.UInt32.t)) ==> p == 0.5R))) ==
;         any_result ==>
;         (forall (x: PulseCore.FractionalPermission.perm).
;             (* - Could not prove post-condition *)
;             FStar.UInt.size 0 32 /\
;             (forall (any_result: Prims.bool).
;                 x = (0ul <: FStar.UInt32.t) == any_result ==>
;                 (forall (k: Prims.pure_post Pulse.Lib.Core.slprop).
;                     (forall (x: Pulse.Lib.Core.slprop). {:pattern Prims.guard_free (k x)}
;                         ((match x = (0ul <: FStar.UInt32.t) with
;                             | true -> v
;                             | _ -> Pulse.Lib.Core.emp) ==
;                           x ==>
;                           FStar.UInt.size 0 32 /\
;                           ((x == (0ul <: FStar.UInt32.t) ==> x == 1.0R) ==> FStar.UInt.size 0 32) /\
;                           (forall (any_result: Prims.prop).
;                               (x == (0ul <: FStar.UInt32.t) ==> x == 1.0R) /\
;                               (~(x == (0ul <: FStar.UInt32.t)) ==> x == 0.5R) ==
;                               any_result ==>
;                               (forall (any_result: Pulse.Lib.Core.slprop).
;                                   Pulse.Lib.Core.pure ((x == (0ul <: FStar.UInt32.t) ==> x == 1.0R) /\
;                                       (~(x == (0ul <: FStar.UInt32.t)) ==> x == 0.5R)) ==
;                                   any_result ==>
;                                   (forall (any_result: Pulse.Lib.Core.slprop).
;                                       (match x = (0ul <: FStar.UInt32.t) with
;                                         | true -> v
;                                         | _ -> Pulse.Lib.Core.emp) **
;                                       Pulse.Lib.Core.pure ((x == (0ul <: FStar.UInt32.t) ==>
;                                             x == 1.0R) /\
;                                           (~(x == (0ul <: FStar.UInt32.t)) ==> x == 0.5R)) ==
;                                       any_result ==>
;                                       (forall (any_result: Pulse.Lib.Core.slprop).
;                                           Pulse.Class.PtsTo.pts_to gr x **
;                                           (match x = (0ul <: FStar.UInt32.t) with
;                                             | true -> v
;                                             | _ -> Pulse.Lib.Core.emp) **
;                                           Pulse.Lib.Core.pure ((x == (0ul <: FStar.UInt32.t) ==>
;                                                 x == 1.0R) /\
;                                               (~(x == (0ul <: FStar.UInt32.t)) ==> x == 0.5R)) ==
;                                           any_result ==>
;                                           FStar.UInt.size 0 32 /\
;                                           (forall (any_result: Prims.bool).
;                                               x = (0ul <: FStar.UInt32.t) == any_result ==>
;                                               (forall (k: Prims.pure_post Pulse.Lib.Core.slprop).
;                                                   (forall (x: Pulse.Lib.Core.slprop).
;                                                       {:pattern Prims.guard_free (k x)}
;                                                       ((match x = (0ul <: FStar.UInt32.t) with
;                                                           | true -> v
;                                                           | _ -> Pulse.Lib.Core.emp) ==
;                                                         x ==>
;                                                         FStar.UInt.size 0 32 /\
;                                                         ((x == (0ul <: FStar.UInt32.t) ==> x == 1.0R
;                                                           ) ==>
;                                                           FStar.UInt.size 0 32) /\
;                                                         (forall (any_result: Prims.prop).
;                                                             (x == (0ul <: FStar.UInt32.t) ==>
;                                                               x == 1.0R) /\
;                                                             (~(x == (0ul <: FStar.UInt32.t)) ==>
;                                                               x == 0.5R) ==
;                                                             any_result ==>
;                                                             (forall (any_result:
;                                                                 Pulse.Lib.Core.slprop).
;                                                                 Pulse.Lib.Core.pure ((x ==
;                                                                       (0ul <: FStar.UInt32.t) ==>
;                                                                       x == 1.0R) /\
;                                                                     (~(x == (0ul <: FStar.UInt32.t)) ==>
;                                                                       x == 0.5R)) ==
;                                                                 any_result ==>
;                                                                 (forall (any_result:
;                                                                     Pulse.Lib.Core.slprop).
;                                                                     (match
;                                                                         x = (0ul <: FStar.UInt32.t)
;                                                                       with
;                                                                       | true -> v
;                                                                       | _ -> Pulse.Lib.Core.emp) **
;                                                                     Pulse.Lib.Core.pure ((x ==
;                                                                           (0ul <: FStar.UInt32.t) ==>
;                                                                           x == 1.0R) /\
;                                                                         (~(x ==
;                                                                             (0ul <: FStar.UInt32.t)) ==>
;                                                                           x == 0.5R)) ==
;                                                                     any_result ==>
;                                                                     FStar.UInt.size 0 32 /\
;                                                                     (forall (any_result: Prims.bool)
;                                                                       .
;                                                                         x = (0ul <: FStar.UInt32.t) ==
;                                                                         any_result ==>
;                                                                         (forall (k:
;                                                                             Prims.pure_post Pulse.Lib.Core.slprop
;                                                                             ).
;                                                                             (forall (x:
;                                                                                 Pulse.Lib.Core.slprop)
;                                                                               .
;                                                                                 {:pattern
; 
;                                                                                   Prims.guard_free (k
;                                                                                         x)}
;                                                                                 ((match
;                                                                                       x =
;                                                                                       (0ul
;                                                                                         <:
;                                                                                         FStar.UInt32.t
;                                                                                       )
;                                                                                     with
;                                                                                     | true -> v
;                                                                                     | _ ->
;                                                                                       Pulse.Lib.Core.emp
;                                                                                   ) ==
;                                                                                   x ==>
;                                                                                   FStar.UInt.size 0
;                                                                                     32 /\
;                                                                                   ((x ==
;                                                                                       (0ul
;                                                                                         <:
;                                                                                         FStar.UInt32.t
;                                                                                       ) ==>
;                                                                                       x == 1.0R) ==>
;                                                                                     FStar.UInt.size 0
;                                                                                       32) /\
;                                                                                   (forall (any_result:
;                                                                                       Prims.prop).
;                                                                                       (x ==
;                                                                                         (0ul
;                                                                                           <:
;                                                                                           FStar.UInt32.t
;                                                                                         ) ==>
;                                                                                         x == 1.0R) /\
;                                                                                       (~(x ==
;                                                                                           (0ul
;                                                                                             <:
;                                                                                             FStar.UInt32.t
;                                                                                           )) ==>
;                                                                                         x == 0.5R) ==
;                                                                                       any_result ==>
;                                                                                       (forall (any_result:
;                                                                                           Pulse.Lib.Core.slprop)
;                                                                                         .
;                                                                                           Pulse.Lib.Core.pure
;                                                                                             ((x ==
;                                                                                                 (0ul
;                                                                                                   <:
;                                                                                                   FStar.UInt32.t
;                                                                                                 ) ==>
;                                                                                                 x ==
;                                                                                                 1.0R
;                                                                                               ) /\
;                                                                                               (~(x ==
;                                                                                                   (0ul
;                                                                                                     <:
;                                                                                                     FStar.UInt32.t
;                                                                                                   )) ==>
;                                                                                                 x ==
;                                                                                                 0.5R
;                                                                                               )) ==
;                                                                                           any_result ==>
;                                                                                           FStar.UInt.size
;                                                                                             0
;                                                                                             32 /\
;                                                                                           ((x ==
;                                                                                               (0ul
;                                                                                                 <:
;                                                                                                 FStar.UInt32.t
;                                                                                               ) ==>
;                                                                                               x ==
;                                                                                               1.0R) ==>
;                                                                                             FStar.UInt.size
;                                                                                               0
;                                                                                               32) /\
;                                                                                           (forall (any_result:
;                                                                                               Prims.prop)
;                                                                                             .
;                                                                                               (x ==
;                                                                                                 (0ul
;                                                                                                   <:
;                                                                                                   FStar.UInt32.t
;                                                                                                 ) ==>
;                                                                                                 x ==
;                                                                                                 1.0R
;                                                                                               ) /\
;                                                                                               (~(x ==
;                                                                                                   (0ul
;                                                                                                     <:
;                                                                                                     FStar.UInt32.t
;                                                                                                   )) ==>
;                                                                                                 x ==
;                                                                                                 0.5R
;                                                                                               ) ==
;                                                                                               any_result ==>
;                                                                                               (forall
;                                                                                                   (any_result:
;                                                                                                   Pulse.Lib.Core.slprop)
;                                                                                                 .
;                                                                                                   Pulse.Lib.Core.pure
;                                                                                                     (
;                                                                                                       (
;                                                                                                         x ==
;                                                                                                         (
;                                                                                                           0ul
;                                                                                                           <:
;                                                                                                           FStar.UInt32.t
;                                                                                                         ) ==>
;                                                                                                         x ==
;                                                                                                         1.0R
;                                                                                                       ) /\
;                                                                                                       (
;                                                                                                         ~(
;                                                                                                           x ==
;                                                                                                           (
;                                                                                                             0ul
;                                                                                                             <:
;                                                                                                             FStar.UInt32.t
;                                                                                                           )
;                                                                                                         ) ==>
;                                                                                                         x ==
;                                                                                                         0.5R
;                                                                                                       )
;                                                                                                     )
;                                                                                                    ==
;                                                                                                   any_result ==>
;                                                                                                   FStar.UInt.size
;                                                                                                     0
;                                                                                                     32
;                                                                                                    /\
;                                                                                                   ((x ==
;                                                                                                       (
;                                                                                                         0ul
;                                                                                                         <:
;                                                                                                         FStar.UInt32.t
;                                                                                                       ) ==>
;                                                                                                       x ==
;                                                                                                       1.0R
;                                                                                                     ) ==>
;                                                                                                     FStar.UInt.size
;                                                                                                       0
;                                                                                                       32
; 
;                                                                                                   ))
;                                                                                           )))) ==>
;                                                                                 k x) ==>
;                                                                             (x =
;                                                                               (0ul <: FStar.UInt32.t
;                                                                               ) ==
;                                                                               true ==>
;                                                                               (forall (any_result:
;                                                                                   Pulse.Lib.Core.slprop)
;                                                                                 .
;                                                                                   k any_result)) /\
;                                                                             (~(x =
;                                                                                 (0ul
;                                                                                   <:
;                                                                                   FStar.UInt32.t) =
;                                                                                 true) ==>
;                                                                               (forall (b:
;                                                                                   Prims.bool).
;                                                                                   x =
;                                                                                   (0ul
;                                                                                     <:
;                                                                                     FStar.UInt32.t) ==
;                                                                                   b ==>
;                                                                                   (forall (any_result:
;                                                                                       Pulse.Lib.Core.slprop)
;                                                                                     .
;                                                                                       k any_result))
;                                                                             ))))))) ==>
;                                                       k x) ==>
;                                                   (x = (0ul <: FStar.UInt32.t) == true ==>
;                                                     (forall (any_result: Pulse.Lib.Core.slprop).
;                                                         k any_result)) /\
;                                                   (~(x = (0ul <: FStar.UInt32.t) = true) ==>
;                                                     (forall (b: Prims.bool).
;                                                         x = (0ul <: FStar.UInt32.t) == b ==>
;                                                         (forall (any_result: Pulse.Lib.Core.slprop).
;                                                             k any_result)))))))))) ==>
;                         k x) ==>
;                     (x = (0ul <: FStar.UInt32.t) == true ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop). k any_result)) /\
;                     (~(x = (0ul <: FStar.UInt32.t) = true) ==>
;                       (forall (b: Prims.bool).
;                           x = (0ul <: FStar.UInt32.t) == b ==>
;                           (forall (any_result: Pulse.Lib.Core.slprop). k any_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_send_lock_inv_aux’
(push) ;; push{0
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
       (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Pulse.Lib.Send.is_send @x2)))
      ;; def=Pulse.Lib.SpinLock.fst(39,2-39,27); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.UInt32.t Dummy_value))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
         (and
          ;; def=Pulse.Lib.SpinLock.fst(39,2-39,27); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 PulseCore.FractionalPermission.perm)
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
             (and
              ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(31,23-31,26)
              (or
               label_1
               ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                (FStar.UInt.size (BoxInt 0) (BoxInt 32))))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.bool)
                  ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                  (=
                   (Prims.op_Equality
                    (FStar.UInt32.t Dummy_value)
                    @x4
                    (FStar.UInt32.uint_to_t (BoxInt 0)))
                   @x6))
                 ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType
                      @x7
                      (Prims.pure_post
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       Pulse.Lib.Core.slprop))
                     ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                     (forall ((@x8 Term))
                      (! (implies
                        (implies
                         ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (=
                          (let
                            ((@lb9
                              (Prims.op_Equality
                               (FStar.UInt32.t Dummy_value)
                               @x4
                               (FStar.UInt32.uint_to_t (BoxInt 0)))))
                           (ite (= @lb9 (BoxBool true)) @x2 (Pulse.Lib.Core.emp Dummy_value)))
                          @x8)
                         ;; def=FStar.UInt32.fsti(377,2-377,13); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (and
                          ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(32,27-32,30)
                          (or
                           label_2
                           ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                           (Valid
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (FStar.UInt.size (BoxInt 0) (BoxInt 32))))
                          (implies
                           ;; def=Pulse.Lib.SpinLock.fst(32,21-32,45); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                           (implies
                            ;; def=Pulse.Lib.SpinLock.fst(32,22-32,30); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (= @x4 (FStar.UInt32.uint_to_t (BoxInt 0)))
                            ;; def=Pulse.Lib.SpinLock.fst(32,35-32,44); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (= @x5 (BoxReal 1.0)))
                           ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(33,28-33,31)
                           (or
                            label_3
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (Valid
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                             (FStar.UInt.size (BoxInt 0) (BoxInt 32)))))))
                        ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                        (Valid
                         ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (ApplyTT @x7 @x8)))
                       :weight 0
                       :pattern ((ApplyTT @x7 @x8))
                       :qid @query.5)))
                    ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                    (and
                     (implies
                      ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                      (=
                       (Prims.op_Equality
                        (FStar.UInt32.t Dummy_value)
                        @x4
                        (FStar.UInt32.uint_to_t (BoxInt 0)))
                       (BoxBool true))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                      (forall ((@x8 Term))
                       (! (implies
                         (HasType @x8 Pulse.Lib.Core.slprop)
                         ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (Valid
                          ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                          (ApplyTT @x7 @x8)))
                        :qid @query.6)))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                      (not
                       ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                       (=
                        (Prims.op_Equality
                         (FStar.UInt32.t Dummy_value)
                         @x4
                         (FStar.UInt32.uint_to_t (BoxInt 0)))
                        (BoxBool true)))
                      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.bool)
                          ;; def=Pulse.Lib.SpinLock.fst(31,19-31,42); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                          (=
                           (Prims.op_Equality
                            (FStar.UInt32.t Dummy_value)
                            @x4
                            (FStar.UInt32.uint_to_t (BoxInt 0)))
                           @x8))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (forall ((@x9 Term))
                          (! (implies
                            (HasType @x9 Pulse.Lib.Core.slprop)
                            ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (Valid
                             ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                             (ApplyTT @x7 @x9)))
                           :qid @query.8)))
                        :qid @query.7)))))
                   :qid @query.4)))
                :qid @query.3))))
            :qid @query.2))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
              ;; def=Pulse.Lib.Send.fsti(209,28-209,29); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
              (= (Tm_abs_7eb2b5766621a6df8e3984d4b9b44354 @x0 @x4 @x1 @x2) @x5))
             ;; def=Pulse.Lib.SpinLock.fst(39,2-39,27); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 PulseCore.FractionalPermission.perm)
                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                (and
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(31,23-31,26)
                 (or
                  label_4
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                   (FStar.UInt.size (BoxInt 0) (BoxInt 32))))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.bool)
                     ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                     (=
                      (Prims.op_Equality
                       (FStar.UInt32.t Dummy_value)
                       @x4
                       (FStar.UInt32.uint_to_t (BoxInt 0)))
                      @x7))
                    ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType
                         @x8
                         (Prims.pure_post
                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                          Pulse.Lib.Core.slprop))
                        ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                        (forall ((@x9 Term))
                         (! (implies
                           (implies
                            ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (=
                             (let
                               ((@lb10
                                 (Prims.op_Equality
                                  (FStar.UInt32.t Dummy_value)
                                  @x4
                                  (FStar.UInt32.uint_to_t (BoxInt 0)))))
                              (ite (= @lb10 (BoxBool true)) @x2 (Pulse.Lib.Core.emp Dummy_value)))
                             @x9)
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (and
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(32,27-32,30)
                             (or
                              label_5
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                              (Valid
                               ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                               (FStar.UInt.size (BoxInt 0) (BoxInt 32))))
                             (implies
                              ;; def=Pulse.Lib.SpinLock.fst(32,21-32,45); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                              (implies
                               ;; def=Pulse.Lib.SpinLock.fst(32,22-32,30); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                               (= @x4 (FStar.UInt32.uint_to_t (BoxInt 0)))
                               ;; def=Pulse.Lib.SpinLock.fst(32,35-32,44); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                               (= @x6 (BoxReal 1.0)))
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(33,28-33,31)
                              (or
                               label_6
                               ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                               (Valid
                                ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                (FStar.UInt.size (BoxInt 0) (BoxInt 32)))))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 Prims.prop)
                                 ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                 (=
                                  (Prims.l_and
                                   (Prims.l_imp
                                    (Prims.eq2
                                     U_zero
                                     (FStar.UInt32.t Dummy_value)
                                     @x4
                                     (FStar.UInt32.uint_to_t (BoxInt 0)))
                                    (Prims.eq2 U_zero FStar.Real.real @x6 (BoxReal 1.0)))
                                   (Prims.l_imp
                                    (Prims.l_not
                                     (Prims.eq2
                                      U_zero
                                      (FStar.UInt32.t Dummy_value)
                                      @x4
                                      (FStar.UInt32.uint_to_t (BoxInt 0))))
                                    (Prims.eq2 U_zero FStar.Real.real @x6 (BoxReal 0.5))))
                                  @x10))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 Pulse.Lib.Core.slprop)
                                    ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                    (=
                                     (Pulse.Lib.Core.pure
                                      (Prims.l_and
                                       (Prims.l_imp
                                        (Prims.eq2
                                         U_zero
                                         (FStar.UInt32.t Dummy_value)
                                         @x4
                                         (FStar.UInt32.uint_to_t (BoxInt 0)))
                                        (Prims.eq2 U_zero FStar.Real.real @x6 (BoxReal 1.0)))
                                       (Prims.l_imp
                                        (Prims.l_not
                                         (Prims.eq2
                                          U_zero
                                          (FStar.UInt32.t Dummy_value)
                                          @x4
                                          (FStar.UInt32.uint_to_t (BoxInt 0))))
                                        (Prims.eq2 U_zero FStar.Real.real @x6 (BoxReal 0.5)))))
                                     @x11))
                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (and
                                       (HasType @x12 Pulse.Lib.Core.slprop)
                                       ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                       (=
                                        (Pulse.Lib.Core.op_Star_Star
                                         (let
                                           ((@lb13
                                             (Prims.op_Equality
                                              (FStar.UInt32.t Dummy_value)
                                              @x4
                                              (FStar.UInt32.uint_to_t (BoxInt 0)))))
                                          (ite
                                           (= @lb13 (BoxBool true))
                                           @x2
                                           (Pulse.Lib.Core.emp Dummy_value)))
                                         (Pulse.Lib.Core.pure
                                          (Prims.l_and
                                           (Prims.l_imp
                                            (Prims.eq2
                                             U_zero
                                             (FStar.UInt32.t Dummy_value)
                                             @x4
                                             (FStar.UInt32.uint_to_t (BoxInt 0)))
                                            (Prims.eq2 U_zero FStar.Real.real @x6 (BoxReal 1.0)))
                                           (Prims.l_imp
                                            (Prims.l_not
                                             (Prims.eq2
                                              U_zero
                                              (FStar.UInt32.t Dummy_value)
                                              @x4
                                              (FStar.UInt32.uint_to_t (BoxInt 0))))
                                            (Prims.eq2 U_zero FStar.Real.real @x6 (BoxReal 0.5))))))
                                        @x12))
                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                      (forall ((@x13 Term))
                                       (! (implies
                                         (and
                                          (HasType @x13 Pulse.Lib.Core.slprop)
                                          ;; def=Pulse.Lib.Send.fsti(208,24-208,25); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                          (=
                                           (Pulse.Lib.Core.op_Star_Star
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
                                                  (Pulse.Lib.GhostReference.ref
                                                   U_zero
                                                   (FStar.UInt32.t Dummy_value)))
                                                 (FStar.UInt32.t Dummy_value))
                                                (Pulse.Lib.GhostReference.has_pts_to_ref
                                                 U_zero
                                                 (FStar.UInt32.t Dummy_value)))
                                               @x1)
                                              @x6)
                                             @x4)
                                            (Pulse.Lib.Core.op_Star_Star
                                             (let
                                               ((@lb14
                                                 (Prims.op_Equality
                                                  (FStar.UInt32.t Dummy_value)
                                                  @x4
                                                  (FStar.UInt32.uint_to_t (BoxInt 0)))))
                                              (ite
                                               (= @lb14 (BoxBool true))
                                               @x2
                                               (Pulse.Lib.Core.emp Dummy_value)))
                                             (Pulse.Lib.Core.pure
                                              (Prims.l_and
                                               (Prims.l_imp
                                                (Prims.eq2
                                                 U_zero
                                                 (FStar.UInt32.t Dummy_value)
                                                 @x4
                                                 (FStar.UInt32.uint_to_t (BoxInt 0)))
                                                (Prims.eq2 U_zero FStar.Real.real @x6 (BoxReal 1.0)))
                                               (Prims.l_imp
                                                (Prims.l_not
                                                 (Prims.eq2
                                                  U_zero
                                                  (FStar.UInt32.t Dummy_value)
                                                  @x4
                                                  (FStar.UInt32.uint_to_t (BoxInt 0))))
                                                (Prims.eq2 U_zero FStar.Real.real @x6 (BoxReal 0.5)))))))
                                           @x13))
                                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                         (and
                                          ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(31,23-31,26)
                                          (or
                                           label_7
                                           ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                           (Valid
                                            ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                            (FStar.UInt.size (BoxInt 0) (BoxInt 32))))
                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (HasType @x14 Prims.bool)
                                              ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                              (=
                                               (Prims.op_Equality
                                                (FStar.UInt32.t Dummy_value)
                                                @x4
                                                (FStar.UInt32.uint_to_t (BoxInt 0)))
                                               @x14))
                                             ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                             (forall ((@x15 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x15
                                                  (Prims.pure_post
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   Pulse.Lib.Core.slprop))
                                                 ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                 (forall ((@x16 Term))
                                                  (! (implies
                                                    (implies
                                                     ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                     (=
                                                      (let
                                                        ((@lb17
                                                          (Prims.op_Equality
                                                           (FStar.UInt32.t Dummy_value)
                                                           @x4
                                                           (FStar.UInt32.uint_to_t (BoxInt 0)))))
                                                       (ite
                                                        (= @lb17 (BoxBool true))
                                                        @x2
                                                        (Pulse.Lib.Core.emp Dummy_value)))
                                                      @x16)
                                                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                     (and
                                                      ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(32,27-32,30)
                                                      (or
                                                       label_8
                                                       ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                       (Valid
                                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                        (FStar.UInt.size (BoxInt 0) (BoxInt 32))))
                                                      (implies
                                                       ;; def=Pulse.Lib.SpinLock.fst(32,21-32,45); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                       (implies
                                                        ;; def=Pulse.Lib.SpinLock.fst(32,22-32,30); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                        (= @x4 (FStar.UInt32.uint_to_t (BoxInt 0)))
                                                        ;; def=Pulse.Lib.SpinLock.fst(32,35-32,44); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                        (= @x6 (BoxReal 1.0)))
                                                       ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(33,28-33,31)
                                                       (or
                                                        label_9
                                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                        (Valid
                                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                         (FStar.UInt.size (BoxInt 0) (BoxInt 32)))))
                                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                      (forall ((@x17 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x17 Prims.prop)
                                                          ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                          (=
                                                           (Prims.l_and
                                                            (Prims.l_imp
                                                             (Prims.eq2
                                                              U_zero
                                                              (FStar.UInt32.t Dummy_value)
                                                              @x4
                                                              (FStar.UInt32.uint_to_t (BoxInt 0)))
                                                             (Prims.eq2
                                                              U_zero
                                                              FStar.Real.real
                                                              @x6
                                                              (BoxReal 1.0)))
                                                            (Prims.l_imp
                                                             (Prims.l_not
                                                              (Prims.eq2
                                                               U_zero
                                                               (FStar.UInt32.t Dummy_value)
                                                               @x4
                                                               (FStar.UInt32.uint_to_t (BoxInt 0))))
                                                             (Prims.eq2
                                                              U_zero
                                                              FStar.Real.real
                                                              @x6
                                                              (BoxReal 0.5))))
                                                           @x17))
                                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                         (forall ((@x18 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x18 Pulse.Lib.Core.slprop)
                                                             ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                             (=
                                                              (Pulse.Lib.Core.pure
                                                               (Prims.l_and
                                                                (Prims.l_imp
                                                                 (Prims.eq2
                                                                  U_zero
                                                                  (FStar.UInt32.t Dummy_value)
                                                                  @x4
                                                                  (FStar.UInt32.uint_to_t (BoxInt 0)))
                                                                 (Prims.eq2
                                                                  U_zero
                                                                  FStar.Real.real
                                                                  @x6
                                                                  (BoxReal 1.0)))
                                                                (Prims.l_imp
                                                                 (Prims.l_not
                                                                  (Prims.eq2
                                                                   U_zero
                                                                   (FStar.UInt32.t Dummy_value)
                                                                   @x4
                                                                   (FStar.UInt32.uint_to_t
                                                                    (BoxInt 0))))
                                                                 (Prims.eq2
                                                                  U_zero
                                                                  FStar.Real.real
                                                                  @x6
                                                                  (BoxReal 0.5)))))
                                                              @x18))
                                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                            (forall ((@x19 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x19 Pulse.Lib.Core.slprop)
                                                                ;; def=Pulse.Lib.Send.fsti(208,24-208,25); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                (=
                                                                 (Pulse.Lib.Core.op_Star_Star
                                                                  (let
                                                                    ((@lb20
                                                                      (Prims.op_Equality
                                                                       (FStar.UInt32.t Dummy_value)
                                                                       @x4
                                                                       (FStar.UInt32.uint_to_t
                                                                        (BoxInt 0)))))
                                                                   (ite
                                                                    (= @lb20 (BoxBool true))
                                                                    @x2
                                                                    (Pulse.Lib.Core.emp Dummy_value)))
                                                                  (Pulse.Lib.Core.pure
                                                                   (Prims.l_and
                                                                    (Prims.l_imp
                                                                     (Prims.eq2
                                                                      U_zero
                                                                      (FStar.UInt32.t Dummy_value)
                                                                      @x4
                                                                      (FStar.UInt32.uint_to_t
                                                                       (BoxInt 0)))
                                                                     (Prims.eq2
                                                                      U_zero
                                                                      FStar.Real.real
                                                                      @x6
                                                                      (BoxReal 1.0)))
                                                                    (Prims.l_imp
                                                                     (Prims.l_not
                                                                      (Prims.eq2
                                                                       U_zero
                                                                       (FStar.UInt32.t Dummy_value)
                                                                       @x4
                                                                       (FStar.UInt32.uint_to_t
                                                                        (BoxInt 0))))
                                                                     (Prims.eq2
                                                                      U_zero
                                                                      FStar.Real.real
                                                                      @x6
                                                                      (BoxReal 0.5))))))
                                                                 @x19))
                                                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                               (and
                                                                ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(31,23-31,26)
                                                                (or
                                                                 label_10
                                                                 ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                 (Valid
                                                                  ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                  (FStar.UInt.size
                                                                   (BoxInt 0)
                                                                   (BoxInt 32))))
                                                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                (forall ((@x20 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType @x20 Prims.bool)
                                                                    ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                    (=
                                                                     (Prims.op_Equality
                                                                      (FStar.UInt32.t Dummy_value)
                                                                      @x4
                                                                      (FStar.UInt32.uint_to_t
                                                                       (BoxInt 0)))
                                                                     @x20))
                                                                   ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                   (forall ((@x21 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x21
                                                                        (Prims.pure_post
                                                                         (U_succ
                                                                          (U_succ
                                                                           (U_succ (U_succ U_zero))))
                                                                         Pulse.Lib.Core.slprop))
                                                                       ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                       (forall ((@x22 Term))
                                                                        (! (implies
                                                                          (implies
                                                                           ;; def=Pulse.Lib.Send.fsti(208,22-208,23); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                           (=
                                                                            (let
                                                                              ((@lb23
                                                                                (Prims.op_Equality
                                                                                 (FStar.UInt32.t
                                                                                  Dummy_value)
                                                                                 @x4
                                                                                 (FStar.UInt32.uint_to_t
                                                                                  (BoxInt 0)))))
                                                                             (ite
                                                                              (=
                                                                               @lb23
                                                                               (BoxBool true))
                                                                              @x2
                                                                              (Pulse.Lib.Core.emp
                                                                               Dummy_value)))
                                                                            @x22)
                                                                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                           (and
                                                                            ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(32,27-32,30)
                                                                            (or
                                                                             label_11
                                                                             ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                             (Valid
                                                                              ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                              (FStar.UInt.size
                                                                               (BoxInt 0)
                                                                               (BoxInt 32))))
                                                                            (implies
                                                                             ;; def=Pulse.Lib.SpinLock.fst(32,21-32,45); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                             (implies
                                                                              ;; def=Pulse.Lib.SpinLock.fst(32,22-32,30); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                              (=
                                                                               @x4
                                                                               (FStar.UInt32.uint_to_t
                                                                                (BoxInt 0)))
                                                                              ;; def=Pulse.Lib.SpinLock.fst(32,35-32,44); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                              (= @x6 (BoxReal 1.0)))
                                                                             ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(33,28-33,31)
                                                                             (or
                                                                              label_12
                                                                              ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                              (Valid
                                                                               ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                               (FStar.UInt.size
                                                                                (BoxInt 0)
                                                                                (BoxInt 32)))))
                                                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                            (forall ((@x23 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x23
                                                                                 Prims.prop)
                                                                                ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                (=
                                                                                 (Prims.l_and
                                                                                  (Prims.l_imp
                                                                                   (Prims.eq2
                                                                                    U_zero
                                                                                    (FStar.UInt32.t
                                                                                     Dummy_value)
                                                                                    @x4
                                                                                    (FStar.UInt32.uint_to_t
                                                                                     (BoxInt 0)))
                                                                                   (Prims.eq2
                                                                                    U_zero
                                                                                    FStar.Real.real
                                                                                    @x6
                                                                                    (BoxReal 1.0)))
                                                                                  (Prims.l_imp
                                                                                   (Prims.l_not
                                                                                    (Prims.eq2
                                                                                     U_zero
                                                                                     (FStar.UInt32.t
                                                                                      Dummy_value)
                                                                                     @x4
                                                                                     (FStar.UInt32.uint_to_t
                                                                                      (BoxInt 0))))
                                                                                   (Prims.eq2
                                                                                    U_zero
                                                                                    FStar.Real.real
                                                                                    @x6
                                                                                    (BoxReal 0.5))))
                                                                                 @x23))
                                                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                               (forall ((@x24 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x24
                                                                                    Pulse.Lib.Core.slprop)
                                                                                   ;; def=Pulse.Lib.Send.fsti(208,24-208,25); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                   (=
                                                                                    (Pulse.Lib.Core.pure
                                                                                     (Prims.l_and
                                                                                      (Prims.l_imp
                                                                                       (Prims.eq2
                                                                                        U_zero
                                                                                        (FStar.UInt32.t
                                                                                         Dummy_value)
                                                                                        @x4
                                                                                        (FStar.UInt32.uint_to_t
                                                                                         (BoxInt 0)))
                                                                                       (Prims.eq2
                                                                                        U_zero
                                                                                        FStar.Real.real
                                                                                        @x6
                                                                                        (BoxReal 1.0)))
                                                                                      (Prims.l_imp
                                                                                       (Prims.l_not
                                                                                        (Prims.eq2
                                                                                         U_zero
                                                                                         (FStar.UInt32.t
                                                                                          Dummy_value)
                                                                                         @x4
                                                                                         (FStar.UInt32.uint_to_t
                                                                                          (BoxInt 0))))
                                                                                       (Prims.eq2
                                                                                        U_zero
                                                                                        FStar.Real.real
                                                                                        @x6
                                                                                        (BoxReal 0.5)))))
                                                                                    @x24))
                                                                                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                  (and
                                                                                   ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(32,27-32,30)
                                                                                   (or
                                                                                    label_13
                                                                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                    (Valid
                                                                                     ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                     (FStar.UInt.size
                                                                                      (BoxInt 0)
                                                                                      (BoxInt 32))))
                                                                                   (implies
                                                                                    ;; def=Pulse.Lib.SpinLock.fst(32,21-32,45); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                    (implies
                                                                                     ;; def=Pulse.Lib.SpinLock.fst(32,22-32,30); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                     (=
                                                                                      @x4
                                                                                      (FStar.UInt32.uint_to_t
                                                                                       (BoxInt 0)))
                                                                                     ;; def=Pulse.Lib.SpinLock.fst(32,35-32,44); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                     (=
                                                                                      @x6
                                                                                      (BoxReal 1.0)))
                                                                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(33,28-33,31)
                                                                                    (or
                                                                                     label_14
                                                                                     ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                     (Valid
                                                                                      ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                      (FStar.UInt.size
                                                                                       (BoxInt 0)
                                                                                       (BoxInt 32)))))
                                                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                   (forall
                                                                                     ((@x25 Term))
                                                                                    (! (implies
                                                                                      (and
                                                                                       (HasType
                                                                                        @x25
                                                                                        Prims.prop)
                                                                                       ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                       (=
                                                                                        (Prims.l_and
                                                                                         (Prims.l_imp
                                                                                          (Prims.eq2
                                                                                           U_zero
                                                                                           (FStar.UInt32.t
                                                                                            Dummy_value)
                                                                                           @x4
                                                                                           (FStar.UInt32.uint_to_t
                                                                                            (BoxInt
                                                                                             0)))
                                                                                          (Prims.eq2
                                                                                           U_zero
                                                                                           FStar.Real.real
                                                                                           @x6
                                                                                           (BoxReal
                                                                                            1.0)))
                                                                                         (Prims.l_imp
                                                                                          (Prims.l_not
                                                                                           (Prims.eq2
                                                                                            U_zero
                                                                                            (FStar.UInt32.t
                                                                                             Dummy_value)
                                                                                            @x4
                                                                                            (FStar.UInt32.uint_to_t
                                                                                             (BoxInt
                                                                                              0))))
                                                                                          (Prims.eq2
                                                                                           U_zero
                                                                                           FStar.Real.real
                                                                                           @x6
                                                                                           (BoxReal
                                                                                            0.5))))
                                                                                        @x25))
                                                                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                      (forall
                                                                                        ((@x26 Term))
                                                                                       (! (implies
                                                                                         (and
                                                                                          (HasType
                                                                                           @x26
                                                                                           Pulse.Lib.Core.slprop)
                                                                                          ;; def=Pulse.Lib.Send.fsti(206,27-206,28); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                          (=
                                                                                           (Pulse.Lib.Core.pure
                                                                                            (Prims.l_and
                                                                                             (Prims.l_imp
                                                                                              (Prims.eq2
                                                                                               U_zero
                                                                                               (FStar.UInt32.t
                                                                                                Dummy_value)
                                                                                               @x4
                                                                                               (FStar.UInt32.uint_to_t
                                                                                                (BoxInt
                                                                                                 0)))
                                                                                              (Prims.eq2
                                                                                               U_zero
                                                                                               FStar.Real.real
                                                                                               @x6
                                                                                               (BoxReal
                                                                                                1.0)))
                                                                                             (Prims.l_imp
                                                                                              (Prims.l_not
                                                                                               (Prims.eq2
                                                                                                U_zero
                                                                                                (FStar.UInt32.t
                                                                                                 Dummy_value)
                                                                                                @x4
                                                                                                (FStar.UInt32.uint_to_t
                                                                                                 (BoxInt
                                                                                                  0))))
                                                                                              (Prims.eq2
                                                                                               U_zero
                                                                                               FStar.Real.real
                                                                                               @x6
                                                                                               (BoxReal
                                                                                                0.5)))))
                                                                                           @x26))
                                                                                         ;; def=FStar.UInt32.fsti(377,2-377,13); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                         (and
                                                                                          ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                          (or
                                                                                           label_15
                                                                                           ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                           (Valid
                                                                                            ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                            (FStar.UInt.size
                                                                                             (BoxInt
                                                                                              0)
                                                                                             (BoxInt
                                                                                              32))))
                                                                                          (implies
                                                                                           ;; def=Pulse.Lib.SpinLock.fst(32,21-32,45); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                           (implies
                                                                                            ;; def=Pulse.Lib.SpinLock.fst(32,22-32,30); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                            (=
                                                                                             @x4
                                                                                             (FStar.UInt32.uint_to_t
                                                                                              (BoxInt
                                                                                               0)))
                                                                                            ;; def=Pulse.Lib.SpinLock.fst(32,35-32,44); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                            (=
                                                                                             @x6
                                                                                             (BoxReal
                                                                                              1.0)))
                                                                                           ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                           (or
                                                                                            label_16
                                                                                            ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                            (Valid
                                                                                             ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                                             (FStar.UInt.size
                                                                                              (BoxInt
                                                                                               0)
                                                                                              (BoxInt
                                                                                               32)))))))
                                                                                        :qid
                                                                                         @query.30)))
                                                                                     :qid @query.29))))
                                                                                 :qid @query.28)))
                                                                              :qid @query.27))))
                                                                          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                          (Valid
                                                                           ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                           (ApplyTT @x21 @x22)))
                                                                         :weight 0
                                                                         :pattern
                                                                          ((ApplyTT @x21 @x22))
                                                                         :qid @query.26)))
                                                                      ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                      (and
                                                                       (implies
                                                                        ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                        (=
                                                                         (Prims.op_Equality
                                                                          (FStar.UInt32.t
                                                                           Dummy_value)
                                                                          @x4
                                                                          (FStar.UInt32.uint_to_t
                                                                           (BoxInt 0)))
                                                                         (BoxBool true))
                                                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                        (forall ((@x22 Term))
                                                                         (! (implies
                                                                           (HasType
                                                                            @x22
                                                                            Pulse.Lib.Core.slprop)
                                                                           ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                           (Valid
                                                                            ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                            (ApplyTT @x21 @x22)))
                                                                          :qid @query.31)))
                                                                       (implies
                                                                        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                        (not
                                                                         ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                         (=
                                                                          (Prims.op_Equality
                                                                           (FStar.UInt32.t
                                                                            Dummy_value)
                                                                           @x4
                                                                           (FStar.UInt32.uint_to_t
                                                                            (BoxInt 0)))
                                                                          (BoxBool true)))
                                                                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                        (forall ((@x22 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType @x22 Prims.bool)
                                                                            ;; def=Pulse.Lib.SpinLock.fst(31,19-31,42); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                            (=
                                                                             (Prims.op_Equality
                                                                              (FStar.UInt32.t
                                                                               Dummy_value)
                                                                              @x4
                                                                              (FStar.UInt32.uint_to_t
                                                                               (BoxInt 0)))
                                                                             @x22))
                                                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                           (forall ((@x23 Term))
                                                                            (! (implies
                                                                              (HasType
                                                                               @x23
                                                                               Pulse.Lib.Core.slprop)
                                                                              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                              (Valid
                                                                               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                                               (ApplyTT @x21 @x23)))
                                                                             :qid @query.33)))
                                                                          :qid @query.32)))))
                                                                     :qid @query.25)))
                                                                  :qid @query.24))))
                                                              :qid @query.23)))
                                                           :qid @query.22)))
                                                        :qid @query.21))))
                                                    ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                    (Valid
                                                     ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                     (ApplyTT @x15 @x16)))
                                                   :weight 0
                                                   :pattern ((ApplyTT @x15 @x16))
                                                   :qid @query.20)))
                                                ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                (and
                                                 (implies
                                                  ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                  (=
                                                   (Prims.op_Equality
                                                    (FStar.UInt32.t Dummy_value)
                                                    @x4
                                                    (FStar.UInt32.uint_to_t (BoxInt 0)))
                                                   (BoxBool true))
                                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                  (forall ((@x16 Term))
                                                   (! (implies
                                                     (HasType @x16 Pulse.Lib.Core.slprop)
                                                     ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                     (Valid
                                                      ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                      (ApplyTT @x15 @x16)))
                                                    :qid @query.34)))
                                                 (implies
                                                  ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                  (not
                                                   ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                   (=
                                                    (Prims.op_Equality
                                                     (FStar.UInt32.t Dummy_value)
                                                     @x4
                                                     (FStar.UInt32.uint_to_t (BoxInt 0)))
                                                    (BoxBool true)))
                                                  ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                  (forall ((@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x16 Prims.bool)
                                                      ;; def=Pulse.Lib.SpinLock.fst(31,19-31,42); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                      (=
                                                       (Prims.op_Equality
                                                        (FStar.UInt32.t Dummy_value)
                                                        @x4
                                                        (FStar.UInt32.uint_to_t (BoxInt 0)))
                                                       @x16))
                                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                     (forall ((@x17 Term))
                                                      (! (implies
                                                        (HasType @x17 Pulse.Lib.Core.slprop)
                                                        ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                        (Valid
                                                         ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                                         (ApplyTT @x15 @x17)))
                                                       :qid @query.36)))
                                                    :qid @query.35)))))
                                               :qid @query.19)))
                                            :qid @query.18))))
                                        :qid @query.17)))
                                     :qid @query.16)))
                                  :qid @query.15)))
                               :qid @query.14))))
                           ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                           (Valid
                            ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (ApplyTT @x8 @x9)))
                          :weight 0
                          :pattern ((ApplyTT @x8 @x9))
                          :qid @query.13)))
                       ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                       (and
                        (implies
                         ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (=
                          (Prims.op_Equality
                           (FStar.UInt32.t Dummy_value)
                           @x4
                           (FStar.UInt32.uint_to_t (BoxInt 0)))
                          (BoxBool true))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (forall ((@x9 Term))
                          (! (implies
                            (HasType @x9 Pulse.Lib.Core.slprop)
                            ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (Valid
                             ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                             (ApplyTT @x8 @x9)))
                           :qid @query.37)))
                        (implies
                         ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (not
                          ;; def=Pulse.Lib.SpinLock.fst(31,19-31,26); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                          (=
                           (Prims.op_Equality
                            (FStar.UInt32.t Dummy_value)
                            @x4
                            (FStar.UInt32.uint_to_t (BoxInt 0)))
                           (BoxBool true)))
                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Prims.bool)
                             ;; def=Pulse.Lib.SpinLock.fst(31,19-31,42); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                             (=
                              (Prims.op_Equality
                               (FStar.UInt32.t Dummy_value)
                               @x4
                               (FStar.UInt32.uint_to_t (BoxInt 0)))
                              @x9))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                            (forall ((@x10 Term))
                             (! (implies
                               (HasType @x10 Pulse.Lib.Core.slprop)
                               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                               (Valid
                                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.SpinLock.fst(39,2-39,27)
                                (ApplyTT @x8 @x10)))
                              :qid @query.39)))
                           :qid @query.38)))))
                      :qid @query.12)))
                   :qid @query.11))))
               :qid @query.10)))
            :qid @query.9))))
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
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
(echo "label_11")
(echo "label_10")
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

; QUERY ID: (Pulse.Lib.SpinLock.is_send_lock_inv_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.CancellableInvariant.cinv () Term)
; Constructor
(declare-fun Pulse.Lib.SpinLock.Mklock (Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.SpinLock.Mklock_@gr (Term) Term)
; Projector
(declare-fun Pulse.Lib.SpinLock.Mklock_@i (Term) Term)
; Projector
(declare-fun Pulse.Lib.SpinLock.Mklock_@r (Term) Term)
; Constructor
(declare-fun Pulse.Lib.SpinLock.lock () Term)
; Discriminator definition
(define-fun is-Pulse.Lib.SpinLock.Mklock ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 144)
  (=
   __@x0
   (Pulse.Lib.SpinLock.Mklock
    (Pulse.Lib.SpinLock.Mklock_@r __@x0)
    (Pulse.Lib.SpinLock.Mklock_@gr __@x0)
    (Pulse.Lib.SpinLock.Mklock_@i __@x0)))))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-46,9); use=Pulse.Lib.SpinLock.fst(46,5-46,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 144 (Term_constr_id (Pulse.Lib.SpinLock.Mklock @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.SpinLock.Mklock @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Lib.SpinLock.Mklock))
  :named constructor_distinct_Pulse.Lib.SpinLock.Mklock))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! (= 138 (Term_constr_id Pulse.Lib.SpinLock.lock))
  :named constructor_distinct_Pulse.Lib.SpinLock.lock))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-46,9); use=Pulse.Lib.SpinLock.fst(46,5-46,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3) Pulse.Lib.SpinLock.lock)
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
      (HasTypeFuel @u0 @x2 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
      (HasTypeFuel @u0 @x3 Pulse.Lib.CancellableInvariant.cinv)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3) Pulse.Lib.SpinLock.lock))
    :qid data_elim_Pulse.Lib.SpinLock.Mklock))
  :named data_elim_Pulse.Lib.SpinLock.Mklock))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-46,9); use=Pulse.Lib.SpinLock.fst(46,5-46,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
      (HasTypeFuel @u0 @x2 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
      (HasTypeFuel @u0 @x3 Pulse.Lib.CancellableInvariant.cinv))
     (HasTypeFuel @u0 (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3) Pulse.Lib.SpinLock.lock))
    :pattern ((HasTypeFuel @u0 (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3) Pulse.Lib.SpinLock.lock))
    :qid data_typing_intro_Pulse.Lib.SpinLock.Mklock@tok))
  :named data_typing_intro_Pulse.Lib.SpinLock.Mklock@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-46,9); use=Pulse.Lib.SpinLock.fst(46,5-46,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Lib.SpinLock.lock) (is-Pulse.Lib.SpinLock.Mklock @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Lib.SpinLock.lock))
    :qid fuel_guarded_inversion_Pulse.Lib.SpinLock.lock))
  :named fuel_guarded_inversion_Pulse.Lib.SpinLock.lock))
; function token typing
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! (HasType Pulse.Lib.CancellableInvariant.cinv (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.CancellableInvariant.cinv))
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! (HasType Pulse.Lib.SpinLock.lock (Tm_type U_zero)) :named kinding_Pulse.Lib.SpinLock.lock@tok))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-46,9); use=Pulse.Lib.SpinLock.fst(46,5-46,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.SpinLock.Mklock_@gr (Pulse.Lib.SpinLock.Mklock @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Lib.SpinLock.Mklock @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.SpinLock.Mklock_@gr))
  :named projection_inverse_Pulse.Lib.SpinLock.Mklock_@gr))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-46,9); use=Pulse.Lib.SpinLock.fst(46,5-46,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.SpinLock.Mklock_@i (Pulse.Lib.SpinLock.Mklock @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Lib.SpinLock.Mklock @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.SpinLock.Mklock_@i))
  :named projection_inverse_Pulse.Lib.SpinLock.Mklock_@i))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-46,9); use=Pulse.Lib.SpinLock.fst(46,5-46,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.SpinLock.Mklock_@r (Pulse.Lib.SpinLock.Mklock @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Lib.SpinLock.Mklock @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.SpinLock.Mklock_@r))
  :named projection_inverse_Pulse.Lib.SpinLock.Mklock_@r))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock; Namespace Pulse.Lib.SpinLock; Name Pulse.Lib.SpinLock.Mklock; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-46,9); use=Pulse.Lib.SpinLock.fst(46,5-46,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3) Pulse.Lib.SpinLock.lock)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Lib.SpinLock.Mklock @x1 @x2 @x3) Pulse.Lib.SpinLock.lock))
    :qid subterm_ordering_Pulse.Lib.SpinLock.Mklock))
  :named subterm_ordering_Pulse.Lib.SpinLock.Mklock))
; free var typing
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! (HasType Pulse.Lib.CancellableInvariant.cinv (Tm_type U_zero))
  :named typing_Pulse.Lib.CancellableInvariant.cinv))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f9a88d4f329250918f7dfec07abbadea (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named refinement_kinding_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
      (= @x2 (Pulse.Lib.SpinLock.Mklock @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named refinement_interpretation_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
; haseq for Tm_refine_f9a88d4f329250918f7dfec07abbadea
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named haseqTm_refine_f9a88d4f329250918f7dfec07abbadea))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (gr: Pulse.Lib.GhostReference.ref FStar.UInt32.t)
;   (__: Prims.unit)
;   (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (i: Pulse.Lib.CancellableInvariant.cinv)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.squash (l == Pulse.Lib.SpinLock.Mklock r gr i)).
;   r ==
;   (match l as proj_ret returns$ Pulse.Lib.Box.box FStar.UInt32.t with
;     | { r = r ; gr = _ ; i = _ } -> r)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.new_lock] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x2 Prims.unit)
       (HasType @x3 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x4 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x5 Pulse.Lib.SpinLock.lock)
       (HasType @x6 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x5 @x3 @x1 @x4)))
      ;; def=Pulse.Lib.SpinLock.fst(47,2-74,16); use=Pulse.Lib.SpinLock.fst(47,2-74,16)
      (or
       label_1
       ;; def=Pulse.Lib.SpinLock.fst(47,2-74,16); use=Pulse.Lib.SpinLock.fst(47,2-74,16)
       (= @x3 (let ((@lb7 @x5)) (Pulse.Lib.SpinLock.Mklock_@r @lb7)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.new_lock, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f9a88d4f329250918f7dfec07abbadea (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named refinement_kinding_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
      (= @x2 (Pulse.Lib.SpinLock.Mklock @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named refinement_interpretation_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
; haseq for Tm_refine_f9a88d4f329250918f7dfec07abbadea
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named haseqTm_refine_f9a88d4f329250918f7dfec07abbadea))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (gr: Pulse.Lib.GhostReference.ref FStar.UInt32.t)
;   (__: Prims.unit)
;   (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (i: Pulse.Lib.CancellableInvariant.cinv)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.squash (l == Pulse.Lib.SpinLock.Mklock r gr i)).
;   gr ==
;   (match l as proj_ret returns$ Pulse.Lib.GhostReference.ref FStar.UInt32.t with
;     | { r = _ ; gr = gr ; i = _ } -> gr)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.new_lock] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x2 Prims.unit)
       (HasType @x3 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x4 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x5 Pulse.Lib.SpinLock.lock)
       (HasType @x6 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x5 @x3 @x1 @x4)))
      ;; def=Pulse.Lib.SpinLock.fst(48,2-75,17); use=Pulse.Lib.SpinLock.fst(48,2-75,17)
      (or
       label_1
       ;; def=Pulse.Lib.SpinLock.fst(48,2-75,17); use=Pulse.Lib.SpinLock.fst(48,2-75,17)
       (= @x1 (let ((@lb7 @x5)) (Pulse.Lib.SpinLock.Mklock_@gr @lb7)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.new_lock, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f9a88d4f329250918f7dfec07abbadea (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named refinement_kinding_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
      (= @x2 (Pulse.Lib.SpinLock.Mklock @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named refinement_interpretation_Tm_refine_f9a88d4f329250918f7dfec07abbadea))
; haseq for Tm_refine_f9a88d4f329250918f7dfec07abbadea
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(46,5-73,20); use=Pulse.Lib.SpinLock.fst(73,12-73,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f9a88d4f329250918f7dfec07abbadea))
  :named haseqTm_refine_f9a88d4f329250918f7dfec07abbadea))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (gr: Pulse.Lib.GhostReference.ref FStar.UInt32.t)
;   (__: Prims.unit)
;   (r: Pulse.Lib.Box.box FStar.UInt32.t)
;   (i: Pulse.Lib.CancellableInvariant.cinv)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.squash (l == Pulse.Lib.SpinLock.Mklock r gr i)).
;   i ==
;   (match l as proj_ret returns$ Pulse.Lib.CancellableInvariant.cinv with
;     | { r = _ ; gr = _ ; i = i } -> i)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.new_lock] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x2 Prims.unit)
       (HasType @x3 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
       (HasType @x4 Pulse.Lib.CancellableInvariant.cinv)
       (HasType @x5 Pulse.Lib.SpinLock.lock)
       (HasType @x6 (Tm_refine_f9a88d4f329250918f7dfec07abbadea @x5 @x3 @x1 @x4)))
      ;; def=Pulse.Lib.SpinLock.fst(49,2-76,16); use=Pulse.Lib.SpinLock.fst(49,2-76,16)
      (or
       label_1
       ;; def=Pulse.Lib.SpinLock.fst(49,2-76,16); use=Pulse.Lib.SpinLock.fst(49,2-76,16)
       (= @x4 (let ((@lb7 @x5)) (Pulse.Lib.SpinLock.Mklock_@i @lb7)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.new_lock, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (gr: Pulse.Lib.GhostReference.ref FStar.UInt32.t)
;   (__: Prims.unit)
;   (r: Pulse.Lib.Box.box FStar.UInt32.t).
;   FStar.UInt.size 0 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(29,12-33,47): core_check_term
; @Pulse.Lib.SpinLock.fst(29,12-33,47): check_intro_exists
; @Pulse.Lib.SpinLock.fst(70,2-70,28): check_assert
; @Pulse.Lib.SpinLock.fst(70,2-70,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(68,46-78,3): check_bind
; @Pulse.Lib.SpinLock.fst(68,46-78,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(68,46-78,3): check_tot_bind
; @Pulse.Lib.SpinLock.fst(68,46-78,3): Tm_TotBind
; @Pulse.Lib.SpinLock.fst(68,2-68,45): check_bind
; @Pulse.Lib.SpinLock.fst(68,2-68,45): Tm_Bind
; @Pulse.Lib.SpinLock.fst(68,2-68,45): check_assert
; @Pulse.Lib.SpinLock.fst(68,2-68,45): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(66,1-78,3): check_bind
; @Pulse.Lib.SpinLock.fst(66,1-78,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(66,1-78,3): check_tot_bind
; @Pulse.Lib.SpinLock.fst(66,1-78,3): Tm_TotBind
; @Pulse.Lib.SpinLock.fst(66,1-78,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.new_lock] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x2 Prims.unit)
       (HasType @x3 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value))))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size (BoxInt 0) (BoxInt 32)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.new_lock, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Pulse.Lib.CancellableInvariant.active (Term Term) Term)
(declare-fun Pulse.Lib.CancellableInvariant.cinv_vp (Term Term) Term)
(declare-fun Pulse.Lib.CancellableInvariant.iname_of (Term) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_div (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Inv.inv (Term Term) Term)
(declare-fun Pulse.Lib.SpinLock.__proj__Mklock__item__gr (Term) Term)
(declare-fun Pulse.Lib.SpinLock.__proj__Mklock__item__i (Term) Term)
(declare-fun Pulse.Lib.SpinLock.__proj__Mklock__item__r (Term) Term)
(declare-fun Pulse.Lib.SpinLock.lock_acquired (Term) Term)
(declare-fun Pulse.Lib.SpinLock.lock_alive (Term Term Term) Term)
(declare-fun Pulse.Lib.SpinLock.lock_inv (Term Term Term) Term)
(declare-fun Pulse.Lib.SpinLock.lock_inv_aux (Term Term Term) Term)
(declare-fun Tm_abs_81adf00e86d9ea3c9eada37327b20860 (Term Term Term) Term)
; x: FStar.UInt32.t -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05 () Term)
; interpretation_Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05
;;; Fact-ids: Name Pulse.Lib.Primitives.read_atomic; Namespace Pulse.Lib.Primitives
(assert
 (! ;; def=Pulse.Lib.Primitives.fsti(36,15-36,20); use=Pulse.Lib.Primitives.fsti(36,4-36,14)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05)
     (and
      ;; def=Pulse.Lib.Primitives.fsti(36,15-36,20); use=Pulse.Lib.Primitives.fsti(36,4-36,14)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt32.t Dummy_value))
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Primitives_interpretation_Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05))
    :qid Pulse.Lib.Primitives_interpretation_Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05))
  :named Pulse.Lib.Primitives_interpretation_Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for Pulse.Lib.SpinLock.lock_inv_aux
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(28,4-28,16); use=Pulse.Lib.SpinLock.fst(28,4-28,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.SpinLock.lock_inv_aux @x0 @x1 @x2)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (FStar.UInt32.t Dummy_value)
      (Tm_abs_81adf00e86d9ea3c9eada37327b20860 @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.SpinLock.lock_inv_aux @x0 @x1 @x2))
    :qid defn_equation_Pulse.Lib.SpinLock.lock_inv_aux))
  :named defn_equation_Pulse.Lib.SpinLock.lock_inv_aux))
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
; Equation for Pulse.Lib.SpinLock.lock_acquired
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_acquired; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(59,4-59,17); use=Pulse.Lib.SpinLock.fst(59,4-59,17)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.SpinLock.lock_acquired @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
           (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
          (FStar.UInt32.t Dummy_value))
         (Pulse.Lib.GhostReference.has_pts_to_ref U_zero (FStar.UInt32.t Dummy_value)))
        (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x0))
       (BoxReal 0.5))
      (FStar.UInt32.uint_to_t (BoxInt 1))))
    :pattern ((Pulse.Lib.SpinLock.lock_acquired @x0))
    :qid equation_Pulse.Lib.SpinLock.lock_acquired))
  :named equation_Pulse.Lib.SpinLock.lock_acquired))
; Equation for Pulse.Lib.SpinLock.lock_alive
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_alive; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(54,4-54,14); use=Pulse.Lib.SpinLock.fst(54,4-54,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.SpinLock.lock_alive @x0 @x1 @x2)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Inv.inv
       (Pulse.Lib.CancellableInvariant.iname_of (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x0))
       (Pulse.Lib.CancellableInvariant.cinv_vp
        (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x0)
        (Pulse.Lib.SpinLock.lock_inv
         (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x0)
         (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x0)
         @x2)))
      (Pulse.Lib.CancellableInvariant.active (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x0) @x1)))
    :pattern ((Pulse.Lib.SpinLock.lock_alive @x0 @x1 @x2))
    :qid equation_Pulse.Lib.SpinLock.lock_alive))
  :named equation_Pulse.Lib.SpinLock.lock_alive))
; Equation for Pulse.Lib.SpinLock.lock_inv
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(41,4-41,12); use=Pulse.Lib.SpinLock.fst(41,4-41,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.SpinLock.lock_inv @x0 @x1 @x2) (Pulse.Lib.SpinLock.lock_inv_aux @x0 @x1 @x2))
    :pattern ((Pulse.Lib.SpinLock.lock_inv @x0 @x1 @x2))
    :qid equation_Pulse.Lib.SpinLock.lock_inv))
  :named equation_Pulse.Lib.SpinLock.lock_inv))
; Equation for Pulse.Lib.SpinLock.lock_inv_aux
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(28,4-28,16); use=Pulse.Lib.SpinLock.fst(28,4-28,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (Pulse.Lib.SpinLock.lock_inv_aux @x0 @x1 @x2))
     ;; def=Pulse.Lib.SpinLock.fst(29,2-33,47); use=Pulse.Lib.SpinLock.fst(29,2-33,47)
     (Valid
      ;; def=Pulse.Lib.SpinLock.fst(29,2-33,47); use=Pulse.Lib.SpinLock.fst(29,2-33,47)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       (FStar.UInt32.t Dummy_value)
       (Tm_abs_81adf00e86d9ea3c9eada37327b20860 @x0 @x1 @x2))))
    :pattern ((Pulse.Lib.SpinLock.lock_inv_aux @x0 @x1 @x2))
    :qid equation_Pulse.Lib.SpinLock.lock_inv_aux))
  :named equation_Pulse.Lib.SpinLock.lock_inv_aux))
; interpretation_Tm_abs_81adf00e86d9ea3c9eada37327b20860
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_81adf00e86d9ea3c9eada37327b20860 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      PulseCore.FractionalPermission.perm
      (Tm_abs_7eb2b5766621a6df8e3984d4b9b44354 @x1 @x0 @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_81adf00e86d9ea3c9eada37327b20860 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_81adf00e86d9ea3c9eada37327b20860))
  :named interpretation_Tm_abs_81adf00e86d9ea3c9eada37327b20860))
; kinding_Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05
;;; Fact-ids: Name Pulse.Lib.Primitives.read_atomic; Namespace Pulse.Lib.Primitives
(assert
 (! (HasType
   Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05))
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
; Lemma: Pulse.Lib.CancellableInvariant.active_timeless
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.active_timeless; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
      (HasType @x1 PulseCore.FractionalPermission.perm))
     ;; def=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33); use=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33)
     (Valid
      ;; def=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33); use=Pulse.Lib.CancellableInvariant.fsti(39,10-39,33)
      (Pulse.Lib.Core.timeless (Pulse.Lib.CancellableInvariant.active @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.CancellableInvariant.active @x0 @x1)))
    :qid lemma_Pulse.Lib.CancellableInvariant.active_timeless))
  :named lemma_Pulse.Lib.CancellableInvariant.active_timeless))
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
; Projector equation
;;; Fact-ids: Name Pulse.Lib.SpinLock.__proj__Mklock__item__gr; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,2-48,4); use=Pulse.Lib.SpinLock.fst(48,2-48,4)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x0) (Pulse.Lib.SpinLock.Mklock_@gr @x0))
    :pattern ((Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x0))
    :qid proj_equation_Pulse.Lib.SpinLock.Mklock_@gr))
  :named proj_equation_Pulse.Lib.SpinLock.Mklock_@gr))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.SpinLock.__proj__Mklock__item__i; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(49,2-49,3); use=Pulse.Lib.SpinLock.fst(49,2-49,3)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x0) (Pulse.Lib.SpinLock.Mklock_@i @x0))
    :pattern ((Pulse.Lib.SpinLock.__proj__Mklock__item__i @x0))
    :qid proj_equation_Pulse.Lib.SpinLock.Mklock_@i))
  :named proj_equation_Pulse.Lib.SpinLock.Mklock_@i))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.SpinLock.__proj__Mklock__item__r; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(47,2-47,3); use=Pulse.Lib.SpinLock.fst(47,2-47,3)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x0) (Pulse.Lib.SpinLock.Mklock_@r @x0))
    :pattern ((Pulse.Lib.SpinLock.__proj__Mklock__item__r @x0))
    :qid proj_equation_Pulse.Lib.SpinLock.Mklock_@r))
  :named proj_equation_Pulse.Lib.SpinLock.Mklock_@r))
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
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.active; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fsti(34,4-34,10); use=Pulse.Lib.CancellableInvariant.fsti(34,4-34,10)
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
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.cinv_vp; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fsti(28,4-28,11); use=Pulse.Lib.CancellableInvariant.fsti(28,4-28,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.CancellableInvariant.cinv) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.CancellableInvariant.cinv_vp @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.CancellableInvariant.cinv_vp @x0 @x1))
    :qid typing_Pulse.Lib.CancellableInvariant.cinv_vp))
  :named typing_Pulse.Lib.CancellableInvariant.cinv_vp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.CancellableInvariant.iname_of; Namespace Pulse.Lib.CancellableInvariant
(assert
 (! ;; def=Pulse.Lib.CancellableInvariant.fsti(42,4-42,12); use=Pulse.Lib.CancellableInvariant.fsti(42,4-42,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.CancellableInvariant.cinv)
     (HasType (Pulse.Lib.CancellableInvariant.iname_of @x0) Pulse.Lib.Core.iname))
    :pattern ((Pulse.Lib.CancellableInvariant.iname_of @x0))
    :qid typing_Pulse.Lib.CancellableInvariant.iname_of))
  :named typing_Pulse.Lib.CancellableInvariant.iname_of))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.__proj__Mklock__item__gr; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,2-48,4); use=Pulse.Lib.SpinLock.fst(48,2-48,4)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.SpinLock.lock)
     (HasType
      (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x0)
      (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x0))
    :qid typing_Pulse.Lib.SpinLock.__proj__Mklock__item__gr))
  :named typing_Pulse.Lib.SpinLock.__proj__Mklock__item__gr))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.__proj__Mklock__item__i; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(49,2-49,3); use=Pulse.Lib.SpinLock.fst(49,2-49,3)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.SpinLock.lock)
     (HasType (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x0) Pulse.Lib.CancellableInvariant.cinv))
    :pattern ((Pulse.Lib.SpinLock.__proj__Mklock__item__i @x0))
    :qid typing_Pulse.Lib.SpinLock.__proj__Mklock__item__i))
  :named typing_Pulse.Lib.SpinLock.__proj__Mklock__item__i))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.__proj__Mklock__item__r; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(47,2-47,3); use=Pulse.Lib.SpinLock.fst(47,2-47,3)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.SpinLock.lock)
     (HasType
      (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x0)
      (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value))))
    :pattern ((Pulse.Lib.SpinLock.__proj__Mklock__item__r @x0))
    :qid typing_Pulse.Lib.SpinLock.__proj__Mklock__item__r))
  :named typing_Pulse.Lib.SpinLock.__proj__Mklock__item__r))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_acquired; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(59,4-59,17); use=Pulse.Lib.SpinLock.fst(59,4-59,17)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.SpinLock.lock)
     (HasType (Pulse.Lib.SpinLock.lock_acquired @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.SpinLock.lock_acquired @x0))
    :qid typing_Pulse.Lib.SpinLock.lock_acquired))
  :named typing_Pulse.Lib.SpinLock.lock_acquired))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_alive; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(54,4-54,14); use=Pulse.Lib.SpinLock.fst(54,4-54,14)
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
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(41,4-41,12); use=Pulse.Lib.SpinLock.fst(41,4-41,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
      (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.SpinLock.lock_inv @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.SpinLock.lock_inv @x0 @x1 @x2))
    :qid typing_Pulse.Lib.SpinLock.lock_inv))
  :named typing_Pulse.Lib.SpinLock.lock_inv))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(28,4-28,16); use=Pulse.Lib.SpinLock.fst(28,4-28,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Pulse.Lib.Box.box (FStar.UInt32.t Dummy_value)))
      (HasType @x1 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.SpinLock.lock_inv_aux @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.SpinLock.lock_inv_aux @x0 @x1 @x2))
    :qid typing_Pulse.Lib.SpinLock.lock_inv_aux))
  :named typing_Pulse.Lib.SpinLock.lock_inv_aux))
; typing_Tm_abs_81adf00e86d9ea3c9eada37327b20860
;;; Fact-ids: Name Pulse.Lib.SpinLock.lock_inv_aux; Namespace Pulse.Lib.SpinLock
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_81adf00e86d9ea3c9eada37327b20860 @x0 @x1 @x2)
     Tm_arrow_d116bffa3613daf397aa4a0d07e7fa05)
    :pattern ((Tm_abs_81adf00e86d9ea3c9eada37327b20860 @x0 @x1 @x2))
    :qid typing_Tm_abs_81adf00e86d9ea3c9eada37327b20860))
  :named typing_Tm_abs_81adf00e86d9ea3c9eada37327b20860))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)).
;   FStar.UInt.size 1 32 /\ FStar.UInt.size 0 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(101,8-101,22): core_check_term_at_type
; @Pulse.Lib.SpinLock.fst(101,8-101,28): st
; @Pulse.Lib.SpinLock.fst(101,8-101,28): Tm_ST
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_if
; @Pulse.Lib.SpinLock.fst(100,6-127,7): Tm_If
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_tot_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_TotBind
; @Pulse.Lib.SpinLock.fst(98,6-98,35): check_assert
; @Pulse.Lib.SpinLock.fst(98,6-98,35): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(97,6-97,25): check_assert
; @Pulse.Lib.SpinLock.fst(97,6-97,25): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(96,6-96,21): check_assert
; @Pulse.Lib.SpinLock.fst(96,6-96,21): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_ForwardJumpLabel
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true)))))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (and
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (or
        label_1
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
         (FStar.UInt.size (BoxInt 1) (BoxInt 32))))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (or
        label_2
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
         (FStar.UInt.size (BoxInt 0) (BoxInt 32))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
      (=
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
       (FStar.UInt32.uint_to_t (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2)))
    :qid refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; haseq for Tm_refine_5f7c02f9622b38f3a5d29fda968d9758
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0))))
    :qid haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit)
;   (__: Prims.squash (_i7 == 0ul)).
;   _i7 == 0ul
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x7)))
      ;; def=Pulse.Lib.SpinLock.fst(102,26-102,29); use=Pulse.Lib.SpinLock.fst(102,26-102,29)
      (or
       label_1
       ;; def=Pulse.Lib.SpinLock.fst(102,26-102,29); use=Pulse.Lib.SpinLock.fst(102,26-102,29)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x7)
        (FStar.UInt32.uint_to_t (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
      (=
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
       (FStar.UInt32.uint_to_t (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2)))
    :qid refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; haseq for Tm_refine_5f7c02f9622b38f3a5d29fda968d9758
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0))))
    :qid haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit)
;   (__: Prims.squash (_i7 == 0ul)).
;   Pulse.Lib.GhostReference.pts_to l.gr 0ul == Pulse.Lib.GhostReference.pts_to l.gr 0ul
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x7)))
      ;; def=Pulse.Lib.SpinLock.fst(48,14-103,19); use=Pulse.Lib.SpinLock.fst(102,26-103,19)
      (or
       label_1
       ;; def=Pulse.Lib.SpinLock.fst(48,14-103,19); use=Pulse.Lib.SpinLock.fst(102,26-103,19)
       (=
        (Pulse.Lib.GhostReference.pts_to
         U_zero
         (FStar.UInt32.t Dummy_value)
         (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2)
         (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x8)
         (FStar.UInt32.uint_to_t (BoxInt 0)))
        (Pulse.Lib.GhostReference.pts_to
         U_zero
         (FStar.UInt32.t Dummy_value)
         (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2)
         (BoxReal 1.0)
         (FStar.UInt32.uint_to_t (BoxInt 0))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
      (=
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
       (FStar.UInt32.uint_to_t (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2)))
    :qid refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; haseq for Tm_refine_5f7c02f9622b38f3a5d29fda968d9758
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0))))
    :qid haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
(declare-fun Tm_refine_6164d9b106667485d32a033534b8978a (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(112,16-112,20); use=Pulse.Lib.SpinLock.fst(112,16-112,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6164d9b106667485d32a033534b8978a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_kinding_Tm_refine_6164d9b106667485d32a033534b8978a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(112,16-112,20); use=Pulse.Lib.SpinLock.fst(112,16-112,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(112,16-112,20); use=Pulse.Lib.SpinLock.fst(112,16-112,20)
      (= @x2 (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6164d9b106667485d32a033534b8978a @x2)))
    :qid refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
  :named refinement_interpretation_Tm_refine_6164d9b106667485d32a033534b8978a))
; haseq for Tm_refine_6164d9b106667485d32a033534b8978a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(112,16-112,20); use=Pulse.Lib.SpinLock.fst(112,16-112,20)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6164d9b106667485d32a033534b8978a @x0))))
    :qid haseqTm_refine_6164d9b106667485d32a033534b8978a))
  :named haseqTm_refine_6164d9b106667485d32a033534b8978a))


; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit)
;   (__: Prims.squash (_i7 == 0ul)) (__: Prims.unit) (__: Prims.unit) (__: Prims.unit) (b: Prims.bool)
;   (__: Prims.squash (b == true)).
;   v ** Pulse.Class.PtsTo.pts_to l.gr (1ul <: FStar.UInt32.t) ==
;   (match b with
;     | true -> v ** Pulse.Class.PtsTo.pts_to l.gr (1ul <: FStar.UInt32.t)
;     | _ -> Pulse.Lib.Core.emp)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x7))
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit)
       (HasType @x16 Prims.unit)
       (HasType @x17 Prims.bool)
       (HasType @x18 (Tm_refine_6164d9b106667485d32a033534b8978a @x17)))
      ;; def=Pulse.Lib.Primitives.fsti(45,26-45,44); use=Pulse.Lib.Primitives.fsti(45,26-45,44)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fsti(45,26-45,44); use=Pulse.Lib.Primitives.fsti(45,26-45,44)
       (=
        (Pulse.Lib.Core.op_Star_Star
         @x0
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
               (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
              (FStar.UInt32.t Dummy_value))
             (Pulse.Lib.GhostReference.has_pts_to_ref U_zero (FStar.UInt32.t Dummy_value)))
            (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2))
           (BoxReal 0.5))
          (FStar.UInt32.uint_to_t (BoxInt 1))))
        (let ((@lb19 @x17))
         (ite
          (= @lb19 (BoxBool true))
          (Pulse.Lib.Core.op_Star_Star
           @x0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
                 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
                (FStar.UInt32.t Dummy_value))
               (Pulse.Lib.GhostReference.has_pts_to_ref U_zero (FStar.UInt32.t Dummy_value)))
              (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2))
             (BoxReal 0.5))
            (FStar.UInt32.uint_to_t (BoxInt 1))))
          (Pulse.Lib.Core.emp Dummy_value))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b false)).
;   FStar.UInt.size 1 32 /\ FStar.UInt.size 0 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(117,8-117,23): core_check_term_at_type
; @Pulse.Lib.SpinLock.fst(117,8-117,29): st
; @Pulse.Lib.SpinLock.fst(117,8-117,29): Tm_ST
; @Pulse.Lib.SpinLock.fst(117,8-126,9): check_bind
; @Pulse.Lib.SpinLock.fst(117,8-126,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(117,8-126,9): check_bind
; @Pulse.Lib.SpinLock.fst(117,8-126,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_if
; @Pulse.Lib.SpinLock.fst(100,6-127,7): Tm_If
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_tot_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_TotBind
; @Pulse.Lib.SpinLock.fst(98,6-98,35): check_assert
; @Pulse.Lib.SpinLock.fst(98,6-98,35): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(97,6-97,25): check_assert
; @Pulse.Lib.SpinLock.fst(97,6-97,25): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(96,6-96,21): check_assert
; @Pulse.Lib.SpinLock.fst(96,6-96,21): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_ForwardJumpLabel
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool false)))))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (and
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (or
        label_1
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
         (FStar.UInt.size (BoxInt 1) (BoxInt 32))))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (or
        label_2
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
         (FStar.UInt.size (BoxInt 0) (BoxInt 32))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_616f57e023c93921420754bbdb26261e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(123,16-123,21); use=Pulse.Lib.SpinLock.fst(123,16-123,21)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_616f57e023c93921420754bbdb26261e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_616f57e023c93921420754bbdb26261e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_616f57e023c93921420754bbdb26261e))
  :named refinement_kinding_Tm_refine_616f57e023c93921420754bbdb26261e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(123,16-123,21); use=Pulse.Lib.SpinLock.fst(123,16-123,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_616f57e023c93921420754bbdb26261e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(123,16-123,21); use=Pulse.Lib.SpinLock.fst(123,16-123,21)
      (= @x2 (BoxBool false))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_616f57e023c93921420754bbdb26261e @x2)))
    :qid refinement_interpretation_Tm_refine_616f57e023c93921420754bbdb26261e))
  :named refinement_interpretation_Tm_refine_616f57e023c93921420754bbdb26261e))
; haseq for Tm_refine_616f57e023c93921420754bbdb26261e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(123,16-123,21); use=Pulse.Lib.SpinLock.fst(123,16-123,21)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_616f57e023c93921420754bbdb26261e @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_616f57e023c93921420754bbdb26261e @x0))))
    :qid haseqTm_refine_616f57e023c93921420754bbdb26261e))
  :named haseqTm_refine_616f57e023c93921420754bbdb26261e))

; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b false)) (__: Prims.unit)
;   (__: Prims.unit) (b: Prims.bool) (__: Prims.squash (b == false)).
;   Pulse.Lib.Core.emp ==
;   (match b with
;     | true -> v ** Pulse.Class.PtsTo.pts_to l.gr (1ul <: FStar.UInt32.t)
;     | _ -> Pulse.Lib.Core.emp)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool false))))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.bool)
       (HasType @x15 (Tm_refine_616f57e023c93921420754bbdb26261e @x14)))
      ;; def=Pulse.Lib.Primitives.fsti(45,26-45,44); use=Pulse.Lib.Primitives.fsti(45,26-45,44)
      (or
       label_1
       ;; def=Pulse.Lib.Primitives.fsti(45,26-45,44); use=Pulse.Lib.Primitives.fsti(45,26-45,44)
       (=
        (Pulse.Lib.Core.emp Dummy_value)
        (let ((@lb16 @x14))
         (ite
          (= @lb16 (BoxBool true))
          (Pulse.Lib.Core.op_Star_Star
           @x0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
                 (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
                (FStar.UInt32.t Dummy_value))
               (Pulse.Lib.GhostReference.has_pts_to_ref U_zero (FStar.UInt32.t Dummy_value)))
              (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2))
             (BoxReal 0.5))
            (FStar.UInt32.uint_to_t (BoxInt 1))))
          (Pulse.Lib.Core.emp Dummy_value))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 6)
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
      (=
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
       (FStar.UInt32.uint_to_t (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2)))
    :qid refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; haseq for Tm_refine_5f7c02f9622b38f3a5d29fda968d9758
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0))))
    :qid haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit)
;   (__: Prims.squash (_i7 == 0ul)) (__: Prims.unit) (__: Prims.unit) (__: Prims.unit).
;   1.0R /. 2.0R >. 0.0R /\ FStar.UInt.size 1 32 /\
;   Pulse.Lib.GhostReference.pts_to l.gr 1ul == Pulse.Lib.GhostReference.pts_to l.gr 1ul
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x7))
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit)
       (HasType @x16 Prims.unit))
      ;; def=Pulse.Lib.SpinLock.fst(48,2-110,37); use=Pulse.Lib.SpinLock.fst(104,11-110,37)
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
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (or
        label_2
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
         (FStar.UInt.size (BoxInt 1) (BoxInt 32))))
       ;; def=Pulse.Lib.SpinLock.fst(48,2-110,37); use=Pulse.Lib.SpinLock.fst(104,11-110,37)
       (or
        label_3
        ;; def=Pulse.Lib.SpinLock.fst(48,2-110,37); use=Pulse.Lib.SpinLock.fst(104,11-110,37)
        (=
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2)
          (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0))
          (FStar.UInt32.uint_to_t (BoxInt 1)))
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2)
          (BoxReal 0.5)
          (FStar.UInt32.uint_to_t (BoxInt 1)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
      (=
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
       (FStar.UInt32.uint_to_t (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2)))
    :qid refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; haseq for Tm_refine_5f7c02f9622b38f3a5d29fda968d9758
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0))))
    :qid haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit)
;   (__: Prims.squash (_i7 == 0ul)) (__: Prims.unit) (__: Prims.unit).
;   1.0R /. 2.0R == 0.5R
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(105,8-105,38): check_assert
; @Pulse.Lib.SpinLock.fst(105,8-105,38): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(104,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(102,8-102,29): check_assert
; @Pulse.Lib.SpinLock.fst(102,8-102,29): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_if
; @Pulse.Lib.SpinLock.fst(100,6-127,7): Tm_If
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_tot_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_TotBind
; @Pulse.Lib.SpinLock.fst(98,6-98,35): check_assert
; @Pulse.Lib.SpinLock.fst(98,6-98,35): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(97,6-97,25): check_assert
; @Pulse.Lib.SpinLock.fst(97,6-97,25): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(96,6-96,21): check_assert
; @Pulse.Lib.SpinLock.fst(96,6-96,21): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_ForwardJumpLabel
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x7))
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit))
      ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
      (or
       label_1
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Real.op_Slash_Dot (BoxReal 1.0) (BoxReal 2.0)) (BoxReal 0.5))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
      (=
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
       (FStar.UInt32.uint_to_t (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2)))
    :qid refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; haseq for Tm_refine_5f7c02f9622b38f3a5d29fda968d9758
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0))))
    :qid haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit)
;   (__: Prims.squash (_i7 == 0ul)) (__: Prims.unit) (__: Prims.unit).
;   FStar.UInt.size 1 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(29,12-33,47): core_check_term
; @Pulse.Lib.SpinLock.fst(29,12-33,47): check_intro_exists
; @Pulse.Lib.SpinLock.fst(105,8-105,38): check_assert
; @Pulse.Lib.SpinLock.fst(105,8-105,38): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(104,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(102,8-102,29): check_assert
; @Pulse.Lib.SpinLock.fst(102,8-102,29): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_if
; @Pulse.Lib.SpinLock.fst(100,6-127,7): Tm_If
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_tot_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_TotBind
; @Pulse.Lib.SpinLock.fst(98,6-98,35): check_assert
; @Pulse.Lib.SpinLock.fst(98,6-98,35): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(97,6-97,25): check_assert
; @Pulse.Lib.SpinLock.fst(97,6-97,25): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(96,6-96,21): check_assert
; @Pulse.Lib.SpinLock.fst(96,6-96,21): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_ForwardJumpLabel
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x7))
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size (BoxInt 1) (BoxInt 32)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_kinding_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
      (=
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
       (FStar.UInt32.uint_to_t (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x2)))
    :qid refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named refinement_interpretation_Tm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; haseq for Tm_refine_5f7c02f9622b38f3a5d29fda968d9758
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-99,29); use=Pulse.Lib.SpinLock.fst(29,12-101,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x0))))
    :qid haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
  :named haseqTm_refine_5f7c02f9622b38f3a5d29fda968d9758))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)) (__: Prims.unit)
;   (__: Prims.squash (_i7 == 0ul)) (__: Prims.unit) (__: Prims.unit).
;   1.0R /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(29,15-33,47): core_check_term
; @Pulse.Lib.SpinLock.fst(29,15-33,47): check_intro_exists
; @Pulse.Lib.SpinLock.fst(105,8-105,38): check_assert
; @Pulse.Lib.SpinLock.fst(105,8-105,38): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(104,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(104,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(103,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(102,8-102,29): check_assert
; @Pulse.Lib.SpinLock.fst(102,8-102,29): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_if
; @Pulse.Lib.SpinLock.fst(100,6-127,7): Tm_If
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_tot_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_TotBind
; @Pulse.Lib.SpinLock.fst(98,6-98,35): check_assert
; @Pulse.Lib.SpinLock.fst(98,6-98,35): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(97,6-97,25): check_assert
; @Pulse.Lib.SpinLock.fst(97,6-97,25): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(96,6-96,21): check_assert
; @Pulse.Lib.SpinLock.fst(96,6-96,21): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_ForwardJumpLabel
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool true))))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_5f7c02f9622b38f3a5d29fda968d9758 @x7))
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit))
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_i7: FStar.Ghost.erased FStar.UInt32.t)
;   (_p8: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)))
;   (b: Prims.bool) (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b false)) (__: Prims.unit).
;   (_i7 == 0ul ==> _p8 == 1.0R) /\ (~(_i7 == 0ul) ==> _p8 == 0.5R)
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(118,8-118,38): check_assert
; @Pulse.Lib.SpinLock.fst(118,8-118,38): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(117,8-126,9): check_bind
; @Pulse.Lib.SpinLock.fst(117,8-126,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(117,8-126,9): check_bind
; @Pulse.Lib.SpinLock.fst(117,8-126,9): Tm_Bind
; @Pulse.Lib.SpinLock.fst(101,8-115,9): check_if
; @Pulse.Lib.SpinLock.fst(100,6-127,7): Tm_If
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): check_tot_bind
; @Pulse.Lib.SpinLock.fst(98,36-127,7): Tm_TotBind
; @Pulse.Lib.SpinLock.fst(98,6-98,35): check_assert
; @Pulse.Lib.SpinLock.fst(98,6-98,35): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(97,6-97,25): check_assert
; @Pulse.Lib.SpinLock.fst(97,6-97,25): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(96,6-96,21): check_assert
; @Pulse.Lib.SpinLock.fst(96,6-96,21): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): check_bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_Bind
; @Pulse.Lib.SpinLock.fst(95,6-127,7): Tm_ForwardJumpLabel
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x9 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x7 @x8))
       (HasType @x10 Prims.bool)
       (HasType
        @x11
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x10 (BoxBool false))))
       (HasType @x12 Prims.unit))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (and
       (implies
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x7)
         (FStar.UInt32.uint_to_t (BoxInt 0)))
        ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
        (or
         label_1
         ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
         (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x8) (BoxReal 1.0))))
       (implies
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (not
         ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
         (=
          (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x7)
          (FStar.UInt32.uint_to_t (BoxInt 0))))
        ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
        (or
         label_2
         ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
         (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x8) (BoxReal 0.5))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 11)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.elift2 (Universe Universe Universe Term Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.mem_iname (Term Term) Term)
(declare-fun Pulse.Lib.Core.mem_inv (Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_atomic (Universe Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Primitives.cond (Term Term Term) Term)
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
(declare-fun Tm_abs_d9c46c7c0075d5728f3a77d6608ed134 () Term)
; b: Prims.bool -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b () Term)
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
; Discriminator definition
(define-fun is-PulseCore.Observability.Neutral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 PulseCore.Observability.Neutral)))
; Discriminator definition
(define-fun is-PulseCore.Observability.Observable ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 PulseCore.Observability.Observable)))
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
;;; Fact-ids: Name PulseCore.Observability.observability; Namespace PulseCore.Observability; Name PulseCore.Observability.Neutral; Namespace PulseCore.Observability; Name PulseCore.Observability.Observable; Namespace PulseCore.Observability
(assert
 (! (HasType PulseCore.Observability.observability (Tm_type U_zero))
  :named kinding_PulseCore.Observability.observability@tok))
; kinding_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b
;;; Fact-ids: Name Pulse.Lib.Primitives.cas; Namespace Pulse.Lib.Primitives
(assert
 (! (HasType
   Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b))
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
; typing_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134
;;; Fact-ids: Name Pulse.Lib.Core.mem_iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Tm_abs_d9c46c7c0075d5728f3a77d6608ed134 Tm_ghost_arrow_66cdb1c3a526ab9c1aee4ab42a0c1c1e)
  :named typing_Tm_abs_d9c46c7c0075d5728f3a77d6608ed134))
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
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))


(declare-fun Tm_abs_546af1017e2dc8624abcd1213813eea3 (Term Term Term) Term)
; typing_Tm_abs_546af1017e2dc8624abcd1213813eea3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,65-90,76); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x0 @x1 @x2)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_546af1017e2dc8624abcd1213813eea3 @x0 @x1 @x2))
    :qid typing_Tm_abs_546af1017e2dc8624abcd1213813eea3))
  :named typing_Tm_abs_546af1017e2dc8624abcd1213813eea3))
; interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,65-90,76); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.op_Star_Star
       (Pulse.Lib.CancellableInvariant.active (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1) @x2)
       (Pulse.Lib.Primitives.cond
        @x0
        (Pulse.Lib.Core.op_Star_Star
         @x3
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
               (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
              (FStar.UInt32.t Dummy_value))
             (Pulse.Lib.GhostReference.has_pts_to_ref U_zero (FStar.UInt32.t Dummy_value)))
            (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1))
           (BoxReal 0.5))
          (FStar.UInt32.uint_to_t (BoxInt 1))))
        (Pulse.Lib.Core.emp Dummy_value)))
      (Pulse.Lib.CancellableInvariant.cinv_vp
       (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
       (Pulse.Lib.SpinLock.lock_inv
        (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x1)
        (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
        @x3))))
    :pattern ((ApplyTT (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3))
  :named interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3))
; _: unit   -> atomic fn        requires CInv.active l.i p ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)        returns x : bool        ensures          (CInv.active l.i p ** cond x (v ** pts_to l.gr (1ul <: U32.t)) emp) **          CInv.cinv_vp l.i (lock_inv l.r l.gr v)
(declare-fun Tm_arrow_8a4f34fc970dc1f5125f45254edc047b (Term Term Term) Term)
; kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x2 @x3 @x4)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt_atomic
           U_zero
           Prims.bool
           PulseCore.Observability.Observable@tok
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.CancellableInvariant.active
             (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
             @x2)
            (Pulse.Lib.CancellableInvariant.cinv_vp
             (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
             (Pulse.Lib.SpinLock.lock_inv
              (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x1)
              (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
              @x3)))
           (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; __: unit -> _: unit   -> atomic fn        requires CInv.active l.i p ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)        returns x : bool        ensures          (CInv.active l.i p ** cond x (v ** pts_to l.gr (1ul <: U32.t)) emp) **          CInv.cinv_vp l.i (lock_inv l.r l.gr v)
(declare-fun Tm_arrow_5c6da0e14730577e77c4981126a09184 (Term Term Term) Term)
; kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x3 @x4)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x1 @x2 @x3))
     (and
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x1 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (k:
;   (__: Prims.unit -> _: Prims.unit
;       -> atomic fn
;            requires
;              Pulse.Lib.CancellableInvariant.active l.i p **
;              Pulse.Lib.CancellableInvariant.cinv_vp l.i (Pulse.Lib.SpinLock.lock_inv l.r l.gr v)
;            returns x : Prims.bool
;            ensures
;              (Pulse.Lib.CancellableInvariant.active l.i p **
;              Pulse.Lib.Primitives.cond x
;                (v ** Pulse.Class.PtsTo.pts_to l.gr (1ul <: FStar.UInt32.t))
;                Pulse.Lib.Core.emp) **
;              Pulse.Lib.CancellableInvariant.cinv_vp l.i (Pulse.Lib.SpinLock.lock_inv l.r l.gr v))).
;   Prims.op_Negation (Pulse.Lib.Core.mem_inv Pulse.Lib.Core.emp_inames
;         (Pulse.Lib.CancellableInvariant.iname_of l.i))
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(87,29-138,3): core_check_term_at_type
; @Pulse.Lib.SpinLock.fst(87,29-138,3): st
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_ST
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x1 @x0)))
      (or
       label_1
       (not
        (BoxBool_proj_0
         (Pulse.Lib.Core.mem_inv
          (Pulse.Lib.Core.emp_inames Dummy_value)
          (Pulse.Lib.CancellableInvariant.iname_of (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x2)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 12)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))


(declare-fun Tm_abs_546af1017e2dc8624abcd1213813eea3 (Term Term Term) Term)
; typing_Tm_abs_546af1017e2dc8624abcd1213813eea3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,65-90,76); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x0 @x1 @x2)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_546af1017e2dc8624abcd1213813eea3 @x0 @x1 @x2))
    :qid typing_Tm_abs_546af1017e2dc8624abcd1213813eea3))
  :named typing_Tm_abs_546af1017e2dc8624abcd1213813eea3))
; interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,65-90,76); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.op_Star_Star
       (Pulse.Lib.CancellableInvariant.active (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1) @x2)
       (Pulse.Lib.Primitives.cond
        @x0
        (Pulse.Lib.Core.op_Star_Star
         @x3
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
               (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
              (FStar.UInt32.t Dummy_value))
             (Pulse.Lib.GhostReference.has_pts_to_ref U_zero (FStar.UInt32.t Dummy_value)))
            (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1))
           (BoxReal 0.5))
          (FStar.UInt32.uint_to_t (BoxInt 1))))
        (Pulse.Lib.Core.emp Dummy_value)))
      (Pulse.Lib.CancellableInvariant.cinv_vp
       (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
       (Pulse.Lib.SpinLock.lock_inv
        (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x1)
        (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
        @x3))))
    :pattern ((ApplyTT (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3))
  :named interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3))
; _: unit   -> atomic fn        requires CInv.active l.i p ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)        returns x : bool        ensures          (CInv.active l.i p ** cond x (v ** pts_to l.gr (1ul <: U32.t)) emp) **          CInv.cinv_vp l.i (lock_inv l.r l.gr v)
(declare-fun Tm_arrow_8a4f34fc970dc1f5125f45254edc047b (Term Term Term) Term)
; kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x2 @x3 @x4)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt_atomic
           U_zero
           Prims.bool
           PulseCore.Observability.Observable@tok
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.CancellableInvariant.active
             (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
             @x2)
            (Pulse.Lib.CancellableInvariant.cinv_vp
             (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
             (Pulse.Lib.SpinLock.lock_inv
              (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x1)
              (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
              @x3)))
           (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; __: unit -> _: unit   -> atomic fn        requires CInv.active l.i p ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)        returns x : bool        ensures          (CInv.active l.i p ** cond x (v ** pts_to l.gr (1ul <: U32.t)) emp) **          CInv.cinv_vp l.i (lock_inv l.r l.gr v)
(declare-fun Tm_arrow_5c6da0e14730577e77c4981126a09184 (Term Term Term) Term)
; kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x3 @x4)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x1 @x2 @x3))
     (and
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x1 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (k:
;   (__: Prims.unit -> _: Prims.unit
;       -> atomic fn
;            requires
;              Pulse.Lib.CancellableInvariant.active l.i p **
;              Pulse.Lib.CancellableInvariant.cinv_vp l.i (Pulse.Lib.SpinLock.lock_inv l.r l.gr v)
;            returns x : Prims.bool
;            ensures
;              (Pulse.Lib.CancellableInvariant.active l.i p **
;              Pulse.Lib.Primitives.cond x
;                (v ** Pulse.Class.PtsTo.pts_to l.gr (1ul <: FStar.UInt32.t))
;                Pulse.Lib.Core.emp) **
;              Pulse.Lib.CancellableInvariant.cinv_vp l.i (Pulse.Lib.SpinLock.lock_inv l.r l.gr v)))
;   (b: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b true)).
;   FStar.UInt.size 1 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(131,4-131,18): core_check_term_at_type
; @Pulse.Lib.SpinLock.fst(131,4-131,24): st
; @Pulse.Lib.SpinLock.fst(131,4-131,24): Tm_ST
; @Pulse.Lib.SpinLock.fst(131,4-133,26): check_bind
; @Pulse.Lib.SpinLock.fst(131,4-133,26): Tm_Bind
; @Pulse.Lib.SpinLock.fst(131,4-133,26): check_bind
; @Pulse.Lib.SpinLock.fst(131,4-133,26): Tm_Bind
; @Pulse.Lib.SpinLock.fst(131,4-133,26): check_if
; @Pulse.Lib.SpinLock.fst(130,2-138,3): Tm_If
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x1 @x0))
       (HasType @x5 Prims.bool)
       (HasType
        @x6
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x5 (BoxBool true)))))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size (BoxInt 1) (BoxInt 32)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 13)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_57d0db2754b121cf6381a7577d83a5af (Term Term Term) Term)
; typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_57d0db2754b121cf6381a7577d83a5af @x0 @x1 @x2))
    :qid typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named typing_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(83,12-85,25); use=Pulse.Lib.SpinLock.fst(83,12-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.SpinLock.lock_alive @x1 @x2 @x3)
      (Pulse.Lib.Core.op_Star_Star @x3 (Pulse.Lib.SpinLock.lock_acquired @x1))))
    :pattern ((ApplyTT (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
  :named interpretation_Tm_abs_57d0db2754b121cf6381a7577d83a5af))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 (Term Term) Term)
; kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named kinding_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,40-85,25); use=Pulse.Lib.SpinLock.fst(82,40-85,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Pulse.Lib.SpinLock.lock)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.Lib.Core.stt_div
           U_zero
           Prims.unit
           (Pulse.Lib.SpinLock.lock_alive @x3 @x1 @x2)
           (Tm_abs_57d0db2754b121cf6381a7577d83a5af @x3 @x1 @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x1 @x2)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_c8c743453245ef8903db1f17a95db164 (Term) Term)
; kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named kinding_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x2)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1))
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,31-85,25); use=Pulse.Lib.SpinLock.fst(82,31-85,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_f095ac5fb7450e05ca8a80cf0846e617 @x2 @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_c8c743453245ef8903db1f17a95db164))
; l': lock   -> divergent fn        requires lock_alive l' v'        ensures lock_alive l' v' ** v' ** lock_acquired l'
(declare-fun Tm_arrow_03d4acbda9e1204a21886bc337939ac4 () Term)
; kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_03d4acbda9e1204a21886bc337939ac4
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
; interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
     (and
      ;; def=Pulse.Lib.SpinLock.fst(82,19-85,25); use=Pulse.Lib.SpinLock.fst(82,19-85,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Core.slprop)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_c8c743453245ef8903db1f17a95db164 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_03d4acbda9e1204a21886bc337939ac4))


(declare-fun Tm_abs_546af1017e2dc8624abcd1213813eea3 (Term Term Term) Term)
; typing_Tm_abs_546af1017e2dc8624abcd1213813eea3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,65-90,76); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x0 @x1 @x2)
     Tm_arrow_10ba7acdc73aa272ed1874fd738ec14b)
    :pattern ((Tm_abs_546af1017e2dc8624abcd1213813eea3 @x0 @x1 @x2))
    :qid typing_Tm_abs_546af1017e2dc8624abcd1213813eea3))
  :named typing_Tm_abs_546af1017e2dc8624abcd1213813eea3))
; interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,65-90,76); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.op_Star_Star
       (Pulse.Lib.CancellableInvariant.active (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1) @x2)
       (Pulse.Lib.Primitives.cond
        @x0
        (Pulse.Lib.Core.op_Star_Star
         @x3
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (Pulse.Class.PtsTo.pts_to@tok U_zero U_zero)
               (Pulse.Lib.GhostReference.ref U_zero (FStar.UInt32.t Dummy_value)))
              (FStar.UInt32.t Dummy_value))
             (Pulse.Lib.GhostReference.has_pts_to_ref U_zero (FStar.UInt32.t Dummy_value)))
            (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1))
           (BoxReal 0.5))
          (FStar.UInt32.uint_to_t (BoxInt 1))))
        (Pulse.Lib.Core.emp Dummy_value)))
      (Pulse.Lib.CancellableInvariant.cinv_vp
       (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
       (Pulse.Lib.SpinLock.lock_inv
        (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x1)
        (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
        @x3))))
    :pattern ((ApplyTT (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3))
  :named interpretation_Tm_abs_546af1017e2dc8624abcd1213813eea3))
; _: unit   -> atomic fn        requires CInv.active l.i p ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)        returns x : bool        ensures          (CInv.active l.i p ** cond x (v ** pts_to l.gr (1ul <: U32.t)) emp) **          CInv.cinv_vp l.i (lock_inv l.r l.gr v)
(declare-fun Tm_arrow_8a4f34fc970dc1f5125f45254edc047b (Term Term Term) Term)
; kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named kinding_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x2 @x3 @x4)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(89,4-89,19)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt_atomic
           U_zero
           Prims.bool
           PulseCore.Observability.Observable@tok
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.CancellableInvariant.active
             (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
             @x2)
            (Pulse.Lib.CancellableInvariant.cinv_vp
             (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
             (Pulse.Lib.SpinLock.lock_inv
              (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x1)
              (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
              @x3)))
           (Tm_abs_546af1017e2dc8624abcd1213813eea3 @x1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_8a4f34fc970dc1f5125f45254edc047b))
; __: unit -> _: unit   -> atomic fn        requires CInv.active l.i p ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)        returns x : bool        ensures          (CInv.active l.i p ** cond x (v ** pts_to l.gr (1ul <: U32.t)) emp) **          CInv.cinv_vp l.i (lock_inv l.r l.gr v)
(declare-fun Tm_arrow_5c6da0e14730577e77c4981126a09184 (Term Term Term) Term)
; kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named kinding_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x3 @x4)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x1 @x2 @x3))
     (and
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_8a4f34fc970dc1f5125f45254edc047b @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x1 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_5c6da0e14730577e77c4981126a09184))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (acquire:
;   (l': Pulse.Lib.SpinLock.lock
;       -> divergent fn
;            requires Pulse.Lib.SpinLock.lock_alive l' v'
;            ensures Pulse.Lib.SpinLock.lock_alive l' v' ** v' ** Pulse.Lib.SpinLock.lock_acquired l'))
;   (k:
;   (__: Prims.unit -> _: Prims.unit
;       -> atomic fn
;            requires
;              Pulse.Lib.CancellableInvariant.active l.i p **
;              Pulse.Lib.CancellableInvariant.cinv_vp l.i (Pulse.Lib.SpinLock.lock_inv l.r l.gr v)
;            returns x : Prims.bool
;            ensures
;              (Pulse.Lib.CancellableInvariant.active l.i p **
;              Pulse.Lib.Primitives.cond x
;                (v ** Pulse.Class.PtsTo.pts_to l.gr (1ul <: FStar.UInt32.t))
;                Pulse.Lib.Core.emp) **
;              Pulse.Lib.CancellableInvariant.cinv_vp l.i (Pulse.Lib.SpinLock.lock_inv l.r l.gr v)))
;   (b: Prims.bool)
;   (_if_hyp: Prims.squash (Pulse.Lib.Core.rewrites_to_p b false)).
;   FStar.UInt.size 1 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(135,4-135,19): core_check_term_at_type
; @Pulse.Lib.SpinLock.fst(135,4-135,25): st
; @Pulse.Lib.SpinLock.fst(135,4-135,25): Tm_ST
; @Pulse.Lib.SpinLock.fst(135,4-137,13): check_bind
; @Pulse.Lib.SpinLock.fst(135,4-137,13): Tm_Bind
; @Pulse.Lib.SpinLock.fst(135,4-137,13): check_bind
; @Pulse.Lib.SpinLock.fst(135,4-137,13): Tm_Bind
; @Pulse.Lib.SpinLock.fst(131,4-133,26): check_if
; @Pulse.Lib.SpinLock.fst(130,2-138,3): Tm_If
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): check_bind
; @Pulse.Lib.SpinLock.fst(87,29-138,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(87,2-87,28): check_assert
; @Pulse.Lib.SpinLock.fst(87,2-87,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(87,2-138,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.acquire] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Tm_arrow_03d4acbda9e1204a21886bc337939ac4)
       (HasType @x4 (Tm_arrow_5c6da0e14730577e77c4981126a09184 @x2 @x1 @x0))
       (HasType @x5 Prims.bool)
       (HasType
        @x6
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p U_zero Prims.bool @x5 (BoxBool false)))))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size (BoxInt 1) (BoxInt 32)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.acquire, 14)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.unit)
;   (_i6: FStar.Ghost.erased FStar.UInt32.t)
;   (_p7: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i6 == 0ul ==> _p7 == 1.0R) /\ (~(_i6 == 0ul) ==> _p7 == 0.5R))).
;   FStar.UInt.size 1 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(158,4-158,31): core_check_term_at_type
; @Pulse.Lib.SpinLock.fst(158,4-158,31): st
; @Pulse.Lib.SpinLock.fst(158,4-158,31): Tm_ST
; @Pulse.Lib.SpinLock.fst(158,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(158,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(158,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(158,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(157,4-157,36): check_assert
; @Pulse.Lib.SpinLock.fst(157,4-157,36): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(156,4-156,32): check_assert
; @Pulse.Lib.SpinLock.fst(156,4-156,32): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(155,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(155,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(155,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(155,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(154,4-154,28): check_assert
; @Pulse.Lib.SpinLock.fst(154,4-154,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(154,4-166,21): Tm_ForwardJumpLabel
; @Pulse.Lib.SpinLock.fst(150,2-167,3): check_bind
; @Pulse.Lib.SpinLock.fst(150,2-167,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(150,2-169,26): check_bind
; @Pulse.Lib.SpinLock.fst(150,2-169,26): Tm_Bind
; @Pulse.Lib.SpinLock.fst(148,2-148,28): check_assert
; @Pulse.Lib.SpinLock.fst(148,2-148,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(148,2-169,26): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.release] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x7 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x8 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x6 @x7)))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size (BoxInt 1) (BoxInt 32)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.release, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named refinement_kinding_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
      (=
       (FStar.UInt32.uint_to_t (BoxInt 1))
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x2)))
    :qid refinement_interpretation_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named refinement_interpretation_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
; haseq for Tm_refine_99b3b6fea1fd66292d1f030cb14057a0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0))))
    :qid haseqTm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named haseqTm_refine_99b3b6fea1fd66292d1f030cb14057a0))
(declare-fun Tm_refine_94f5a578fde9a0016bf75b04adce7b7c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
      (=
       @x2
       (FStar.Ghost.hide U_zero (FStar.UInt32.t Dummy_value) (FStar.UInt32.uint_to_t (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2)))
    :qid refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; haseq for Tm_refine_94f5a578fde9a0016bf75b04adce7b7c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0))))
    :qid haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_i6: FStar.Ghost.erased FStar.UInt32.t)
;   (_p7: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i6 == 0ul ==> _p7 == 1.0R) /\ (~(_i6 == 0ul) ==> _p7 == 0.5R)))
;   (__: Prims.unit) (__: Prims.squash (1ul == _i6)) (__: Prims.unit) (__: Prims.squash (_i6 == 1ul)).
;   _i6 == 1ul
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.release] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x7 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x8 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x6))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x6)))
      ;; def=Pulse.Lib.SpinLock.fst(161,22-161,25); use=Pulse.Lib.SpinLock.fst(161,22-161,25)
      (or
       label_1
       ;; def=Pulse.Lib.SpinLock.fst(161,22-161,25); use=Pulse.Lib.SpinLock.fst(161,22-161,25)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x6)
        (FStar.UInt32.uint_to_t (BoxInt 1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.release, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named refinement_kinding_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
      (=
       (FStar.UInt32.uint_to_t (BoxInt 1))
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x2)))
    :qid refinement_interpretation_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named refinement_interpretation_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
; haseq for Tm_refine_99b3b6fea1fd66292d1f030cb14057a0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0))))
    :qid haseqTm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named haseqTm_refine_99b3b6fea1fd66292d1f030cb14057a0))
(declare-fun Tm_refine_94f5a578fde9a0016bf75b04adce7b7c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
      (=
       @x2
       (FStar.Ghost.hide U_zero (FStar.UInt32.t Dummy_value) (FStar.UInt32.uint_to_t (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2)))
    :qid refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; haseq for Tm_refine_94f5a578fde9a0016bf75b04adce7b7c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0))))
    :qid haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_i6: FStar.Ghost.erased FStar.UInt32.t)
;   (_p7: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i6 == 0ul ==> _p7 == 1.0R) /\ (~(_i6 == 0ul) ==> _p7 == 0.5R)))
;   (__: Prims.unit) (__: Prims.squash (1ul == _i6)) (__: Prims.unit) (__: Prims.squash (_i6 == 1ul))
;   (__: Prims.unit) (__: Prims.unit).
;   FStar.UInt.size 0 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(29,12-33,47): core_check_term
; @Pulse.Lib.SpinLock.fst(29,12-33,47): check_intro_exists
; @Pulse.Lib.SpinLock.fst(164,4-164,34): check_assert
; @Pulse.Lib.SpinLock.fst(164,4-164,34): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(163,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(163,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(163,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(163,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(162,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(162,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(162,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(162,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(161,4-161,25): check_assert
; @Pulse.Lib.SpinLock.fst(161,4-161,25): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(160,4-160,34): check_assert
; @Pulse.Lib.SpinLock.fst(160,4-160,34): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(159,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(159,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(159,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(159,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(158,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(158,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(158,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(158,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(157,4-157,36): check_assert
; @Pulse.Lib.SpinLock.fst(157,4-157,36): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(156,4-156,32): check_assert
; @Pulse.Lib.SpinLock.fst(156,4-156,32): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(155,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(155,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(155,4-166,21): check_bind
; @Pulse.Lib.SpinLock.fst(155,4-166,21): Tm_Bind
; @Pulse.Lib.SpinLock.fst(154,4-154,28): check_assert
; @Pulse.Lib.SpinLock.fst(154,4-154,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(154,4-166,21): Tm_ForwardJumpLabel
; @Pulse.Lib.SpinLock.fst(150,2-167,3): check_bind
; @Pulse.Lib.SpinLock.fst(150,2-167,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(150,2-169,26): check_bind
; @Pulse.Lib.SpinLock.fst(150,2-169,26): Tm_Bind
; @Pulse.Lib.SpinLock.fst(148,2-148,28): check_assert
; @Pulse.Lib.SpinLock.fst(148,2-148,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(148,2-169,26): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.release] (...)’
(push) ;; push{0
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x7 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x8 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x6))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x6))
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size (BoxInt 0) (BoxInt 32)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.release, 3)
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-33,47); use=Pulse.Lib.SpinLock.fst(29,12-33,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named refinement_kinding_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
      (=
       (FStar.UInt32.uint_to_t (BoxInt 1))
       (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x2)))
    :qid refinement_interpretation_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named refinement_interpretation_Tm_refine_99b3b6fea1fd66292d1f030cb14057a0))
; haseq for Tm_refine_99b3b6fea1fd66292d1f030cb14057a0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-59,43); use=Pulse.Lib.SpinLock.fst(29,12-158,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x0))))
    :qid haseqTm_refine_99b3b6fea1fd66292d1f030cb14057a0))
  :named haseqTm_refine_99b3b6fea1fd66292d1f030cb14057a0))
(declare-fun Tm_refine_94f5a578fde9a0016bf75b04adce7b7c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
      (=
       @x2
       (FStar.Ghost.hide U_zero (FStar.UInt32.t Dummy_value) (FStar.UInt32.uint_to_t (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2)))
    :qid refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; haseq for Tm_refine_94f5a578fde9a0016bf75b04adce7b7c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,12-159,26); use=Pulse.Lib.SpinLock.fst(29,12-159,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0))))
    :qid haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock) (__: Prims.unit) (_: Prims.unit) (__: Prims.unit)
;   (_i6: FStar.Ghost.erased FStar.UInt32.t)
;   (_p7: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((_i6 == 0ul ==> _p7 == 1.0R) /\ (~(_i6 == 0ul) ==> _p7 == 0.5R)))
;   (__: Prims.unit) (__: Prims.squash (1ul == _i6)) (__: Prims.unit) (__: Prims.squash (_i6 == 1ul)).
;   _p7 +. 0.5R >. 0.0R /\
;   Pulse.Lib.GhostReference.pts_to l.gr _i6 == Pulse.Lib.GhostReference.pts_to l.gr _i6
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.release] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x7 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x8 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x6 @x7))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Tm_refine_99b3b6fea1fd66292d1f030cb14057a0 @x6))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x6)))
      ;; def=Pulse.Lib.SpinLock.fst(29,12-160,10); use=Pulse.Lib.SpinLock.fst(29,12-160,31)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot
          (FStar.Real.op_Plus_Dot
           (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x7)
           (BoxReal 0.5))
          (BoxReal 0.0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,12-160,10); use=Pulse.Lib.SpinLock.fst(29,12-160,31)
       (or
        label_2
        ;; def=Pulse.Lib.SpinLock.fst(29,12-160,10); use=Pulse.Lib.SpinLock.fst(29,12-160,31)
        (=
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2)
          (FStar.Real.op_Plus_Dot
           (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x7)
           (BoxReal 0.5))
          (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x6))
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x2)
          (BoxReal 1.0)
          (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x6))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.release, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8 (Term Term Term) Term)
; typing_Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,65-90,76); use=Pulse.Lib.SpinLock.fst(150,2-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8 @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8 @x0 @x1 @x2))
    :qid typing_Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8))
  :named typing_Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8))
; interpretation_Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,65-90,76); use=Pulse.Lib.SpinLock.fst(150,2-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.CancellableInvariant.active (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1) @x2)
      (Pulse.Lib.CancellableInvariant.cinv_vp
       (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
       (Pulse.Lib.SpinLock.lock_inv
        (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x1)
        (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
        @x3))))
    :pattern ((ApplyTT (Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8))
  :named interpretation_Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8))
; _: unit   -> atomic fn        requires          (lock_acquired l ** v ** CInv.active l.i p) ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)        ensures CInv.active l.i p ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)
(declare-fun Tm_arrow_b5415df4d655b96bbd93e60b55d95265 (Term Term Term) Term)
; kinding_Tm_arrow_b5415df4d655b96bbd93e60b55d95265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(150,2-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_b5415df4d655b96bbd93e60b55d95265 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_b5415df4d655b96bbd93e60b55d95265 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_b5415df4d655b96bbd93e60b55d95265))
  :named kinding_Tm_arrow_b5415df4d655b96bbd93e60b55d95265))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(150,2-150,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b5415df4d655b96bbd93e60b55d95265 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b5415df4d655b96bbd93e60b55d95265 @x2 @x3 @x4)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_b5415df4d655b96bbd93e60b55d95265))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_b5415df4d655b96bbd93e60b55d95265))
; interpretation_Tm_arrow_b5415df4d655b96bbd93e60b55d95265
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(150,2-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b5415df4d655b96bbd93e60b55d95265 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Inv.fsti(90,8-90,26); use=Pulse.Lib.SpinLock.fst(150,2-150,17)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt_atomic
           U_zero
           Prims.unit
           PulseCore.Observability.Observable@tok
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Core.op_Star_Star
             (Pulse.Lib.SpinLock.lock_acquired @x1)
             (Pulse.Lib.Core.op_Star_Star
              @x2
              (Pulse.Lib.CancellableInvariant.active
               (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
               @x3)))
            (Pulse.Lib.CancellableInvariant.cinv_vp
             (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x1)
             (Pulse.Lib.SpinLock.lock_inv
              (Pulse.Lib.SpinLock.__proj__Mklock__item__r @x1)
              (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
              @x2)))
           (Tm_abs_061cc51358b3b7707b0cbff4e6c8a3f8 @x1 @x3 @x2))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_b5415df4d655b96bbd93e60b55d95265.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b5415df4d655b96bbd93e60b55d95265 @x1 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_b5415df4d655b96bbd93e60b55d95265))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_b5415df4d655b96bbd93e60b55d95265))
; __: unit -> _: unit   -> atomic fn        requires          (lock_acquired l ** v ** CInv.active l.i p) ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)        ensures CInv.active l.i p ** CInv.cinv_vp l.i (lock_inv l.r l.gr v)
(declare-fun Tm_arrow_f954b10e477329ac381c5e4dc0466ded (Term Term Term) Term)
; kinding_Tm_arrow_f954b10e477329ac381c5e4dc0466ded
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_f954b10e477329ac381c5e4dc0466ded @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_f954b10e477329ac381c5e4dc0466ded @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_f954b10e477329ac381c5e4dc0466ded))
  :named kinding_Tm_arrow_f954b10e477329ac381c5e4dc0466ded))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f954b10e477329ac381c5e4dc0466ded @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f954b10e477329ac381c5e4dc0466ded @x2 @x3 @x4)))
    :qid Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f954b10e477329ac381c5e4dc0466ded))
  :named Pulse.Lib.SpinLock_pre_typing_Tm_arrow_f954b10e477329ac381c5e4dc0466ded))
; interpretation_Tm_arrow_f954b10e477329ac381c5e4dc0466ded
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f954b10e477329ac381c5e4dc0466ded @x1 @x2 @x3))
     (and
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_b5415df4d655b96bbd93e60b55d95265 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f954b10e477329ac381c5e4dc0466ded.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f954b10e477329ac381c5e4dc0466ded @x1 @x2 @x3)))
    :qid Pulse.Lib.SpinLock_interpretation_Tm_arrow_f954b10e477329ac381c5e4dc0466ded))
  :named Pulse.Lib.SpinLock_interpretation_Tm_arrow_f954b10e477329ac381c5e4dc0466ded))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (k:
;   (__: Prims.unit -> _: Prims.unit
;       -> atomic fn
;            requires
;              (Pulse.Lib.SpinLock.lock_acquired l ** v ** Pulse.Lib.CancellableInvariant.active l.i p) **
;              Pulse.Lib.CancellableInvariant.cinv_vp l.i (Pulse.Lib.SpinLock.lock_inv l.r l.gr v)
;            ensures
;              Pulse.Lib.CancellableInvariant.active l.i p **
;              Pulse.Lib.CancellableInvariant.cinv_vp l.i (Pulse.Lib.SpinLock.lock_inv l.r l.gr v))).
;   Prims.op_Negation (Pulse.Lib.Core.mem_inv Pulse.Lib.Core.emp_inames
;         (Pulse.Lib.CancellableInvariant.iname_of l.i))
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(150,2-167,3): core_check_term_at_type
; @Pulse.Lib.SpinLock.fst(150,2-167,3): st
; @Pulse.Lib.SpinLock.fst(150,2-167,3): Tm_ST
; @Pulse.Lib.SpinLock.fst(150,2-169,26): check_bind
; @Pulse.Lib.SpinLock.fst(150,2-169,26): Tm_Bind
; @Pulse.Lib.SpinLock.fst(150,2-167,3): check_bind
; @Pulse.Lib.SpinLock.fst(150,2-167,3): Tm_Bind
; @Pulse.Lib.SpinLock.fst(150,2-169,26): check_bind
; @Pulse.Lib.SpinLock.fst(150,2-169,26): Tm_Bind
; @Pulse.Lib.SpinLock.fst(148,2-148,28): check_assert
; @Pulse.Lib.SpinLock.fst(148,2-148,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(148,2-169,26): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.release] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 (Tm_arrow_f954b10e477329ac381c5e4dc0466ded @x2 @x0 @x1)))
      (or
       label_1
       (not
        (BoxBool_proj_0
         (Pulse.Lib.Core.mem_inv
          (Pulse.Lib.Core.emp_inames Dummy_value)
          (Pulse.Lib.CancellableInvariant.iname_of (Pulse.Lib.SpinLock.__proj__Mklock__item__i @x2)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.release, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fsti(55,10-56,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.SpinLock.fsti(52,0-56,37): post_hint_typing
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Prims.unit))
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

; QUERY ID: (Pulse.Lib.SpinLock.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (p: PulseCore.FractionalPermission.perm).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (l: Pulse.Lib.SpinLock.lock) (x: Prims.unit).
;       (* - Could not prove post-condition *)
;       p /. 2.0R >. 0.0R /\
;       (forall (return_val: PulseCore.FractionalPermission.perm).
;           return_val == p /. 2.0R ==>
;           (forall (any_result: Pulse.Lib.Core.slprop).
;               Pulse.Lib.SpinLock.lock_alive l v == any_result ==> p /. 2.0R >. 0.0R))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.SpinLock.share’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.SpinLock.fsti(52,0-56,37); use=Pulse.Lib.SpinLock.fsti(52,0-56,37)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.SpinLock.fsti(53,13-56,20); use=Pulse.Lib.SpinLock.fsti(53,13-56,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.Lib.SpinLock.fsti(53,25-56,20); use=Pulse.Lib.SpinLock.fsti(53,25-56,20)
         (forall ((@x2 Term) (@x3 Term))
          (! (implies
            (and (HasType @x2 Pulse.Lib.SpinLock.lock) (HasType @x3 Prims.unit))
            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.SpinLock.fsti(55,10-56,20)
            (and
             ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(55,27-55,29)
             (or
              label_1
              ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(55,27-55,29)
              (Valid
               ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(55,27-55,29)
               (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0)) (BoxReal 0.0))))
             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.SpinLock.fsti(55,10-56,20)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 PulseCore.FractionalPermission.perm)
                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.SpinLock.fsti(55,10-56,20)
                 (= @x4 (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0))))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.SpinLock.fsti(55,10-56,20)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Pulse.Lib.Core.slprop)
                    ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.SpinLock.fsti(55,10-56,20)
                    (=
                     (Pulse.Lib.SpinLock.lock_alive
                      @x2
                      (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0))
                      @x0)
                     @x5))
                   ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(56,27-56,29)
                   (or
                    label_2
                    ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(55,10-56,20)
                    (Valid
                     ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(55,10-56,20)
                     (FStar.Real.op_Greater_Dot
                      (FStar.Real.op_Slash_Dot @x1 (BoxReal 2.0))
                      (BoxReal 0.0)))))
                  :qid @query.4)))
               :qid @query.3))))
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

; QUERY ID: (Pulse.Lib.SpinLock.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(177,10-178,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.SpinLock.fst(180,2-183,36): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.share] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Prims.unit))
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

; QUERY ID: (Pulse.Lib.SpinLock.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(182,8-182,18): core_check_term
; check_slprop_with_core
; @Pulse.Lib.SpinLock.fst(182,2-182,36): check_assert
; @Pulse.Lib.SpinLock.fst(182,2-182,36): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(181,2-183,36): check_bind
; @Pulse.Lib.SpinLock.fst(181,2-183,36): Tm_Bind
; @Pulse.Lib.SpinLock.fst(181,2-183,36): check_bind
; @Pulse.Lib.SpinLock.fst(181,2-183,36): Tm_Bind
; @Pulse.Lib.SpinLock.fst(180,2-180,28): check_assert
; @Pulse.Lib.SpinLock.fst(180,2-180,28): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(180,2-183,36): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.share] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 Pulse.Lib.SpinLock.lock)
       (HasType @x3 Prims.unit))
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

; QUERY ID: (Pulse.Lib.SpinLock.share, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.unit).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fsti(63,10-63,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.SpinLock.fsti(59,0-63,36): post_hint_typing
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.SpinLock.lock)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x1 @x2) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (p1: PulseCore.FractionalPermission.perm).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (p2: PulseCore.FractionalPermission.perm).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (l: Pulse.Lib.SpinLock.lock) (x: Prims.unit).
;         (* - Could not prove post-condition *) p1 +. p2 >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.SpinLock.gather’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.SpinLock.fsti(59,0-63,36); use=Pulse.Lib.SpinLock.fsti(59,0-63,36)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.SpinLock.fsti(60,14-63,20); use=Pulse.Lib.SpinLock.fsti(60,14-63,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.Lib.SpinLock.fsti(60,32-63,20); use=Pulse.Lib.SpinLock.fsti(60,32-63,20)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 PulseCore.FractionalPermission.perm)
            ;; def=Pulse.Lib.SpinLock.fsti(60,32-63,20); use=Pulse.Lib.SpinLock.fsti(60,32-63,20)
            (forall ((@x3 Term) (@x4 Term))
             (! (implies
               (and (HasType @x3 Pulse.Lib.SpinLock.lock) (HasType @x4 Prims.unit))
               ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(63,28-63,30)
               (or
                label_1
                ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(63,10-63,20)
                (Valid
                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.SpinLock.fsti(63,10-63,20)
                 (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x1 @x2) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.SpinLock.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.unit).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(192,10-192,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.SpinLock.fst(194,2-197,36): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.gather] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.SpinLock.lock)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x1 @x2) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.gather, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (l: Pulse.Lib.SpinLock.lock)
;   (__: Prims.unit).
;   p1 +. p2 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(197,8-197,18): core_check_term
; check_slprop_with_core
; @Pulse.Lib.SpinLock.fst(197,2-197,35): check_assert
; @Pulse.Lib.SpinLock.fst(197,2-197,35): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(196,2-197,36): check_bind
; @Pulse.Lib.SpinLock.fst(196,2-197,36): Tm_Bind
; @Pulse.Lib.SpinLock.fst(196,2-197,36): check_bind
; @Pulse.Lib.SpinLock.fst(196,2-197,36): Tm_Bind
; @Pulse.Lib.SpinLock.fst(195,2-195,29): check_assert
; @Pulse.Lib.SpinLock.fst(195,2-195,29): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(194,2-194,29): check_assert
; @Pulse.Lib.SpinLock.fst(194,2-194,29): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(194,2-197,36): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.gather] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Pulse.Lib.SpinLock.lock)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x1 @x2) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.gather, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(32,27-210,42); use=Pulse.Lib.SpinLock.fst(32,24-210,42)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(33,28-210,42); use=Pulse.Lib.SpinLock.fst(33,24-210,42)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(33,28-210,42); use=Pulse.Lib.SpinLock.fst(33,24-210,42)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_94f5a578fde9a0016bf75b04adce7b7c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
      (=
       @x2
       (FStar.Ghost.hide U_zero (FStar.UInt32.t Dummy_value) (FStar.UInt32.uint_to_t (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2)))
    :qid refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; haseq for Tm_refine_94f5a578fde9a0016bf75b04adce7b7c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0))))
    :qid haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (l: Pulse.Lib.SpinLock.lock) (__: Prims.unit) (__: Prims.unit)
;   (i: FStar.Ghost.erased FStar.UInt32.t)
;   (_p6: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((i == 0ul ==> _p6 == 1.0R) /\ (~(i == 0ul) ==> _p6 == 0.5R))) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.squash (i == 1ul)).
;   FStar.UInt.size 1 32
; Context: While encoding a query
; @Pulse.Lib.SpinLock.fst(213,47-213,50): core_check_term_at_type
; @Pulse.Lib.SpinLock.fst(213,29-213,50): check_assert
; @Pulse.Lib.SpinLock.fst(213,29-213,50): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(213,2-213,27): check_assert
; @Pulse.Lib.SpinLock.fst(213,2-213,27): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(212,2-215,4): check_bind
; @Pulse.Lib.SpinLock.fst(212,2-215,4): Tm_Bind
; @Pulse.Lib.SpinLock.fst(212,2-215,4): check_bind
; @Pulse.Lib.SpinLock.fst(212,2-215,4): Tm_Bind
; @Pulse.Lib.SpinLock.fst(211,2-215,4): check_bind
; @Pulse.Lib.SpinLock.fst(211,2-215,4): Tm_Bind
; @Pulse.Lib.SpinLock.fst(211,2-215,4): check_bind
; @Pulse.Lib.SpinLock.fst(211,2-215,4): Tm_Bind
; @Pulse.Lib.SpinLock.fst(210,36-210,45): check_assert
; @Pulse.Lib.SpinLock.fst(210,36-210,45): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(210,2-210,34): check_assert
; @Pulse.Lib.SpinLock.fst(210,2-210,34): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(209,2-209,30): check_assert
; @Pulse.Lib.SpinLock.fst(209,2-209,30): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(208,2-215,4): check_bind
; @Pulse.Lib.SpinLock.fst(208,2-215,4): Tm_Bind
; @Pulse.Lib.SpinLock.fst(208,2-215,4): check_bind
; @Pulse.Lib.SpinLock.fst(208,2-215,4): Tm_Bind
; @Pulse.Lib.SpinLock.fst(207,2-215,4): check_bind
; @Pulse.Lib.SpinLock.fst(207,2-215,4): Tm_Bind
; @Pulse.Lib.SpinLock.fst(207,2-215,4): check_bind
; @Pulse.Lib.SpinLock.fst(207,2-215,4): Tm_Bind
; @Pulse.Lib.SpinLock.fst(206,2-206,26): check_assert
; @Pulse.Lib.SpinLock.fst(206,2-206,26): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(205,2-205,31): check_assert
; @Pulse.Lib.SpinLock.fst(205,2-205,31): Tm_ProofHintWithBinders
; @Pulse.Lib.SpinLock.fst(205,2-215,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.free] (...)’
(push) ;; push{0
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
       (HasType @x1 Pulse.Lib.SpinLock.lock)
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x5 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x6 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x4 @x5))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x4)))
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
        (FStar.UInt.size (BoxInt 1) (BoxInt 32)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.free, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(32,27-210,42); use=Pulse.Lib.SpinLock.fst(32,24-210,42)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(33,28-210,42); use=Pulse.Lib.SpinLock.fst(33,24-210,42)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(33,28-210,42); use=Pulse.Lib.SpinLock.fst(33,24-210,42)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_94f5a578fde9a0016bf75b04adce7b7c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
      (=
       @x2
       (FStar.Ghost.hide U_zero (FStar.UInt32.t Dummy_value) (FStar.UInt32.uint_to_t (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2)))
    :qid refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; haseq for Tm_refine_94f5a578fde9a0016bf75b04adce7b7c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0))))
    :qid haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (l: Pulse.Lib.SpinLock.lock) (__: Prims.unit) (__: Prims.unit)
;   (i: FStar.Ghost.erased FStar.UInt32.t)
;   (_p6: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((i == 0ul ==> _p6 == 1.0R) /\ (~(i == 0ul) ==> _p6 == 0.5R))) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.squash (i == 1ul)).
;   i == 1ul
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.free] (...)’
(push) ;; push{0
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
       (HasType @x1 Pulse.Lib.SpinLock.lock)
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x5 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x6 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x4 @x5))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x4)))
      ;; def=Pulse.Lib.SpinLock.fst(213,47-213,50); use=Pulse.Lib.SpinLock.fst(213,47-213,50)
      (or
       label_1
       ;; def=Pulse.Lib.SpinLock.fst(213,47-213,50); use=Pulse.Lib.SpinLock.fst(213,47-213,50)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x4)
        (FStar.UInt32.uint_to_t (BoxInt 1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.free, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2851b744240f9aa0c7308570488a1294 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_kinding_Tm_refine_2851b744240f9aa0c7308570488a1294))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(32,27-210,42); use=Pulse.Lib.SpinLock.fst(32,24-210,42)
       (=
        (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
        (FStar.UInt32.uint_to_t (BoxInt 0)))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 1.0)))
      ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
      (implies
       ;; def=Pulse.Lib.SpinLock.fst(33,28-210,42); use=Pulse.Lib.SpinLock.fst(33,24-210,42)
       (not
        ;; def=Pulse.Lib.SpinLock.fst(33,28-210,42); use=Pulse.Lib.SpinLock.fst(33,24-210,42)
        (=
         (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x2)
         (FStar.UInt32.uint_to_t (BoxInt 0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-33,47); use=Pulse.Lib.SpinLock.fst(29,15-33,47)
       (= (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x3) (BoxReal 0.5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
  :named refinement_interpretation_Tm_refine_2851b744240f9aa0c7308570488a1294))
; haseq for Tm_refine_2851b744240f9aa0c7308570488a1294
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(29,15-210,42); use=Pulse.Lib.SpinLock.fst(29,15-210,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2851b744240f9aa0c7308570488a1294 @x0 @x1))))
    :qid haseqTm_refine_2851b744240f9aa0c7308570488a1294))
  :named haseqTm_refine_2851b744240f9aa0c7308570488a1294))
(declare-fun Tm_refine_94f5a578fde9a0016bf75b04adce7b7c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_kinding_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
      (=
       @x2
       (FStar.Ghost.hide U_zero (FStar.UInt32.t Dummy_value) (FStar.UInt32.uint_to_t (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x2)))
    :qid refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named refinement_interpretation_Tm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; haseq for Tm_refine_94f5a578fde9a0016bf75b04adce7b7c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.SpinLock.fst(48,14-212,24); use=Pulse.Lib.SpinLock.fst(210,41-212,24)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x0))))
    :qid haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
  :named haseqTm_refine_94f5a578fde9a0016bf75b04adce7b7c))
; Encoding query formula : forall (v: Pulse.Lib.Core.slprop) (l: Pulse.Lib.SpinLock.lock) (__: Prims.unit) (__: Prims.unit)
;   (i: FStar.Ghost.erased FStar.UInt32.t)
;   (_p6: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__: Prims.squash ((i == 0ul ==> _p6 == 1.0R) /\ (~(i == 0ul) ==> _p6 == 0.5R))) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.squash (i == 1ul)).
;   _p6 +. 0.5R >. 0.0R /\
;   Pulse.Lib.GhostReference.pts_to l.gr i == Pulse.Lib.GhostReference.pts_to l.gr i
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.SpinLock.free] (...)’
(push) ;; push{0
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
       (HasType @x1 Pulse.Lib.SpinLock.lock)
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit)
       (HasType @x4 (FStar.Ghost.erased U_zero (FStar.UInt32.t Dummy_value)))
       (HasType @x5 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x6 (Tm_refine_2851b744240f9aa0c7308570488a1294 @x4 @x5))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_94f5a578fde9a0016bf75b04adce7b7c @x4)))
      ;; def=Pulse.Lib.SpinLock.fst(29,15-213,8); use=Pulse.Lib.SpinLock.fst(29,15-213,8)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot
          (FStar.Real.op_Plus_Dot
           (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x5)
           (BoxReal 0.5))
          (BoxReal 0.0))))
       ;; def=Pulse.Lib.SpinLock.fst(29,15-213,8); use=Pulse.Lib.SpinLock.fst(29,15-213,8)
       (or
        label_2
        ;; def=Pulse.Lib.SpinLock.fst(29,15-213,8); use=Pulse.Lib.SpinLock.fst(29,15-213,8)
        (=
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
          (FStar.Real.op_Plus_Dot
           (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x5)
           (BoxReal 0.5))
          (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x4))
         (Pulse.Lib.GhostReference.pts_to
          U_zero
          (FStar.UInt32.t Dummy_value)
          (Pulse.Lib.SpinLock.__proj__Mklock__item__gr @x1)
          (BoxReal 1.0)
          (FStar.Ghost.reveal U_zero (FStar.UInt32.t Dummy_value) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.SpinLock.free, 3)
; STATUS: unsat
