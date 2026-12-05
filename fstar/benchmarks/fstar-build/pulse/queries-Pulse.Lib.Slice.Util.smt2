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

(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.SizeT.fits (Term) Term)
(declare-fun FStar.SizeT.t (Dummy_sort) Term)
(declare-fun FStar.SizeT.uint_to_t (Term) Term)
(declare-fun FStar.SizeT.v (Term) Term)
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
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Slice.slice (Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_207024d2522be2ff59992eb07d6dc785 (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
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
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(9,4-9,5); use=FStar.SizeT.fsti(9,4-9,5)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.SizeT.t @u0)))
    :pattern ((FStar.SizeT.t @u0))
    :qid constructor_distinct_FStar.SizeT.t))
  :named constructor_distinct_FStar.SizeT.t))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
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
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
; haseq for Tm_refine_207024d2522be2ff59992eb07d6dc785
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0))))
    :qid haseqTm_refine_207024d2522be2ff59992eb07d6dc785))
  :named haseqTm_refine_207024d2522be2ff59992eb07d6dc785))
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
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_7df43cb9feb536df62477b7b30ce1682
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_7df43cb9feb536df62477b7b30ce1682))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; Lemma: FStar.Seq.Base.hasEq_lemma
;;; Fact-ids: Name FStar.Seq.Base.hasEq_lemma; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
      (Valid
       ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
     (Valid
      ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
      (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1)))
    :qid lemma_FStar.Seq.Base.hasEq_lemma))
  :named lemma_FStar.Seq.Base.hasEq_lemma))
; Lemma: FStar.Seq.Base.lemma_len_append
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_append; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(124,11-124,58); use=FStar.Seq.Base.fsti(124,11-124,58)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
      (Prims.op_Addition (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_append))
  :named lemma_FStar.Seq.Base.lemma_len_append))
; Lemma: FStar.SizeT.fits_at_least_16
;;; Fact-ids: Name FStar.SizeT.fits_at_least_16; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      ;; def=FStar.SizeT.fsti(23,14-23,20); use=FStar.SizeT.fsti(23,14-23,20)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
      ;; def=FStar.SizeT.fsti(23,24-23,35); use=FStar.SizeT.fsti(23,24-23,35)
      (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel (BoxInt 16)))))
     ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fsti(24,13-24,19)
     (Valid
      ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fsti(24,13-24,19)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_at_least_16))
  :named lemma_FStar.SizeT.fits_at_least_16))
; Lemma: FStar.SizeT.fits_lte
;;; Fact-ids: Name FStar.SizeT.fits_lte; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fsti(109,13-109,19)
      (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))
      ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(109,23-109,29)
      (Valid
       ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(109,23-109,29)
       (FStar.SizeT.fits @x1)))
     ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fsti(110,11-110,19)
     (Valid
      ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fsti(110,11-110,19)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0) (FStar.SizeT.fits @x1))
    :qid lemma_FStar.SizeT.fits_lte))
  :named lemma_FStar.SizeT.fits_lte))
; Lemma: FStar.SizeT.fits_nonneg
;;; Fact-ids: Name FStar.SizeT.fits_nonneg; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fsti(14,20-14,26)
      (Valid
       ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fsti(14,20-14,26)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(15,19-15,25); use=FStar.SizeT.fsti(15,19-15,25)
     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_nonneg))
  :named lemma_FStar.SizeT.fits_nonneg))
; Lemma: FStar.SizeT.size_uint_to_t_inj
;;; Fact-ids: Name FStar.SizeT.size_uint_to_t_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fsti(50,14-50,20)
      (Valid
       ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fsti(50,14-50,20)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(51,13-51,33); use=FStar.SizeT.fsti(51,13-51,33)
     (= (FStar.SizeT.v (FStar.SizeT.uint_to_t @x0)) @x0))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid lemma_FStar.SizeT.size_uint_to_t_inj))
  :named lemma_FStar.SizeT.size_uint_to_t_inj))
; Lemma: FStar.SizeT.size_v_inj
;;; Fact-ids: Name FStar.SizeT.size_v_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.SizeT.t Dummy_value))
     ;; def=FStar.SizeT.fsti(45,13-45,33); use=FStar.SizeT.fsti(45,13-45,33)
     (= (FStar.SizeT.uint_to_t (FStar.SizeT.v @x0)) @x0))
    :pattern ((FStar.SizeT.v @x0))
    :qid lemma_FStar.SizeT.size_v_inj))
  :named lemma_FStar.SizeT.size_v_inj))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fsti(40,21-40,29)
      (= (FStar.SizeT.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x2)))
    :qid refinement_interpretation_Tm_refine_207024d2522be2ff59992eb07d6dc785))
  :named refinement_interpretation_Tm_refine_207024d2522be2ff59992eb07d6dc785))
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
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(28,20-28,23); use=FStar.SizeT.fsti(28,20-28,23)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(30,21-30,27)
      (Valid
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(30,21-30,27)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :qid refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
  :named refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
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
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_207024d2522be2ff59992eb07d6dc785))
  :named refinement_kinding_Tm_refine_207024d2522be2ff59992eb07d6dc785))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_7df43cb9feb536df62477b7b30ce1682 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Seq.Base.append; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(58,4-58,10); use=FStar.Seq.Base.fsti(58,4-58,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.append @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.append))
  :named typing_FStar.Seq.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.length; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(26,4-26,10); use=FStar.Seq.Base.fsti(26,4-26,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Seq.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.length))
  :named typing_FStar.Seq.Base.length))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Seq.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid typing_FStar.Seq.Base.seq))
  :named typing_FStar.Seq.Base.seq))
; free var typing
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(11,4-11,8); use=FStar.SizeT.fsti(11,4-11,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.SizeT.fits @x0) Prims.prop))
    :pattern ((FStar.SizeT.fits @x0))
    :qid typing_FStar.SizeT.fits))
  :named typing_FStar.SizeT.fits))
; free var typing
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(9,4-9,5); use=FStar.SizeT.fsti(9,4-9,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.SizeT.t @u0) Prims.eqtype)
    :pattern ((FStar.SizeT.t @u0))
    :qid typing_FStar.SizeT.t))
  :named typing_FStar.SizeT.t))
; free var typing
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,4-38,13); use=FStar.SizeT.fsti(38,4-38,13)
  (forall ((@x0 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(39,12-39,20)
      (Valid
       ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(39,12-39,20)
       (FStar.SizeT.fits @x0))
      (HasType @x0 Prims.int))
     (HasType (FStar.SizeT.uint_to_t @x0) (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0)))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid typing_FStar.SizeT.uint_to_t))
  :named typing_FStar.SizeT.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(28,4-28,5); use=FStar.SizeT.fsti(28,4-28,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.SizeT.t Dummy_value))
     (HasType (FStar.SizeT.v @x0) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((FStar.SizeT.v @x0))
    :qid typing_FStar.SizeT.v))
  :named typing_FStar.SizeT.v))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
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
;;; Fact-ids: Name Pulse.Lib.Slice.slice; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(24,4-24,9); use=Pulse.Lib.Slice.fsti(24,4-24,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (Pulse.Lib.Slice.slice @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Slice.slice @x0))
    :qid typing_Pulse.Lib.Slice.slice))
  :named typing_Pulse.Lib.Slice.slice))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a1ce147c8992137c0360572bb799a9e0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(30,44-30,46); use=Pulse.Lib.Slice.Util.fst(30,44-30,46)
      (=
       (FStar.SizeT.v @x2)
       (FStar.Seq.Base.length
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; haseq for Tm_refine_a1ce147c8992137c0360572bb799a9e0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1))))
    :qid haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Ghost.erased (FStar.Seq.Base.seq t)).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==>
;   0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2)
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(40,9-40,70): core_check_term
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): check_assert
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(40,2-42,14): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.append_split] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x3 @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(40,65-40,66)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(40,65-40,66)
        (FStar.SizeT.fits (FStar.SizeT.v @x3))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(40,34-40,39)
      (and
       (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.append_split, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
; haseq for Tm_refine_0ce91af3d6762ea7d913b870f9e33a01
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1))))
    :qid haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; haseq for Tm_refine_160fe7faad9a466b3cae8455bac5be60
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))))
    :qid haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
; haseq for Tm_refine_1628fa8159c35bdaa68f121a383a6a00
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2))))
    :qid haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
; haseq for Tm_refine_1ba8fd8bb363097813064c67740b2de5
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
; haseq for Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1))))
    :qid haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; haseq for Tm_refine_444061fd0bd0053c4f27fa233082c9ca
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
; haseq for Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; haseq for Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; Lemma: FStar.Seq.Base.lemma_eq_elim
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_elim; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
      (Valid
       ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
       (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Seq.Base.fsti(189,14-189,22)
     (= @x2 @x3))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_elim))
  :named lemma_FStar.Seq.Base.lemma_eq_elim))
; Lemma: FStar.Seq.Base.lemma_eq_intro
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_intro; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.Seq.Base.fsti(177,16-177,37)
      (= (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.Seq.Base.fsti(178,18-178,114)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
         ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.Seq.Base.fsti(178,87-178,113)
         (= (FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4)))
        :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4))
        :qid lemma_FStar.Seq.Base.lemma_eq_intro.1)))
     ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_intro))
  :named lemma_FStar.Seq.Base.lemma_eq_intro))
; Lemma: FStar.Seq.Base.lemma_eq_refl
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_refl; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(183,15-183,25); use=FStar.Seq.Base.fsti(183,15-183,25)
      (= @x2 @x3))
     ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_refl))
  :named lemma_FStar.Seq.Base.lemma_eq_refl))
; Lemma: FStar.Seq.Base.lemma_index_app1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(150,11-150,49); use=FStar.Seq.Base.fsti(150,11-150,49)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app1))
  :named lemma_FStar.Seq.Base.lemma_index_app1))
; Lemma: FStar.Seq.Base.lemma_index_app2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(155,11-155,63); use=FStar.Seq.Base.fsti(155,11-155,63)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index
       @u0
       @x1
       @x3
       (Prims.op_Subtraction @x4 (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app2))
  :named lemma_FStar.Seq.Base.lemma_index_app2))
; Lemma: FStar.Seq.Base.lemma_index_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3)))
     ;; def=FStar.Seq.Base.fsti(160,11-160,53); use=FStar.Seq.Base.fsti(160,11-160,53)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 (Prims.op_Addition @x5 @x3))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_slice))
  :named lemma_FStar.Seq.Base.lemma_index_slice))
; Lemma: FStar.Seq.Base.lemma_len_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(129,11-129,41); use=FStar.Seq.Base.fsti(129,11-129,41)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (Prims.op_Subtraction @x4 @x3)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Base.lemma_len_slice))
  :named lemma_FStar.Seq.Base.lemma_len_slice))
; Lemma: FStar.Seq.Properties.slice_is_empty
;;; Fact-ids: Name FStar.Seq.Properties.slice_is_empty; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(608,11-608,37); use=FStar.Seq.Properties.fsti(608,11-608,37)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3) (FStar.Seq.Base.empty @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3))
    :qid lemma_FStar.Seq.Properties.slice_is_empty))
  :named lemma_FStar.Seq.Properties.slice_is_empty))
; Lemma: FStar.Seq.Properties.slice_length
;;; Fact-ids: Name FStar.Seq.Properties.slice_length; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(616,11-616,38); use=FStar.Seq.Properties.fsti(616,11-616,38)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.slice_length))
  :named lemma_FStar.Seq.Properties.slice_length))
; Lemma: FStar.Seq.Properties.slice_slice
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 Prims.nat)
      (HasType @x6 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x5 @x4 @x3)))
     ;; def=FStar.Seq.Properties.fsti(628,11-628,71); use=FStar.Seq.Properties.fsti(628,11-628,71)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) (Prims.op_Addition @x3 @x6))))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.slice_slice))
  :named lemma_FStar.Seq.Properties.slice_slice))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(46,37-46,47); use=FStar.Seq.Base.fsti(46,37-46,47)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Base.fsti(32,40-32,52)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(382,68-382,87); use=FStar.Seq.Properties.fsti(382,68-382,87)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(625,12-625,20); use=FStar.Seq.Properties.fsti(625,12-625,20)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(625,24-625,37); use=FStar.Seq.Properties.fsti(625,24-625,37)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,94-158,103); use=FStar.Seq.Base.fsti(158,94-158,103)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(153,63-153,88); use=FStar.Seq.Base.fsti(153,63-153,88)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Addition (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
      ;; def=FStar.Seq.Base.fsti(153,92-153,106); use=FStar.Seq.Base.fsti(153,92-153,106)
      (<= (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,60-158,66); use=FStar.Seq.Base.fsti(158,60-158,66)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Base.fsti(158,70-158,83); use=FStar.Seq.Base.fsti(158,70-158,83)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,4-46,9); use=FStar.Seq.Base.fsti(46,4-46,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Seq.Base.empty @u0 @x1) (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
    :pattern ((FStar.Seq.Base.empty @u0 @x1))
    :qid typing_FStar.Seq.Base.empty))
  :named typing_FStar.Seq.Base.empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.equal; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(166,4-166,9); use=FStar.Seq.Base.fsti(166,4-166,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.equal))
  :named typing_FStar.Seq.Base.equal))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,4-32,9); use=FStar.Seq.Base.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (HasType (FStar.Seq.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.index))
  :named typing_FStar.Seq.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,4-64,9); use=FStar.Seq.Base.fsti(64,4-64,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     (HasType (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.slice))
  :named typing_FStar.Seq.Base.slice))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a1ce147c8992137c0360572bb799a9e0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(30,44-30,46); use=Pulse.Lib.Slice.Util.fst(30,44-30,46)
      (=
       (FStar.SizeT.v @x2)
       (FStar.Seq.Base.length
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; haseq for Tm_refine_a1ce147c8992137c0360572bb799a9e0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1))))
    :qid haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i)))).
;   FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2 >= 0 /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2 &&
;   FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2 <=
;   FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2)
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(41,9-41,100): core_check_term
; @Pulse.Lib.Slice.Util.fst(41,2-41,100): check_assert
; @Pulse.Lib.Slice.Util.fst(41,2-41,100): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): check_assert
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(40,2-42,14): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x3 @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (BoxInt 0)
           (FStar.SizeT.v @x3))))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(41,30-41,39)
      (and
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
        (>=
         (BoxInt_proj_0
          (Prims.op_Addition
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))
         (BoxInt_proj_0 (BoxInt 0))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (Prims.op_Addition
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (Prims.op_Addition
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.append_split, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a1ce147c8992137c0360572bb799a9e0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(30,44-30,46); use=Pulse.Lib.Slice.Util.fst(30,44-30,46)
      (=
       (FStar.SizeT.v @x2)
       (FStar.Seq.Base.length
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; haseq for Tm_refine_a1ce147c8992137c0360572bb799a9e0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1))))
    :qid haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i))))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v2
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;             (FStar.SizeT.v i)
;             (FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2)))).
;   FStar.SizeT.v i <= FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2)
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(42,2-42,9): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(42,2-42,13): st
; @Pulse.Lib.Slice.Util.fst(42,2-42,13): Tm_ST
; @Pulse.Lib.Slice.Util.fst(42,2-42,13): Tm_Return
; @Pulse.Lib.Slice.Util.fst(41,2-41,100): check_assert
; @Pulse.Lib.Slice.Util.fst(41,2-41,100): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): check_assert
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(40,2-42,14): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x3 @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (BoxInt 0)
           (FStar.SizeT.v @x3)))))
       (HasType
        @x7
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (FStar.SizeT.v @x3)
           (Prims.op_Addition
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))))
      ;; def=Pulse.Lib.Slice.fsti(156,43-156,45); use=Pulse.Lib.Slice.Util.fst(42,4-42,9)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.fsti(156,43-156,45); use=Pulse.Lib.Slice.Util.fst(42,4-42,9)
       (<=
        (BoxInt_proj_0 (FStar.SizeT.v @x3))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          @x0
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.append_split, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.fst@tok (Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun Pulse.Lib.Slice.pts_to (Term Term Term Term) Term)
; projectee: 'a & 'b -> 'a
(declare-fun Tm_arrow_ce39e16b8bf09895882542d44037788d (Universe Universe) Term)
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
; kick_partial_app
;;; Fact-ids: Name FStar.Reflection.Typing.close_term_bs; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_2a39b34ef69d720d1741f4febcc0bb30))
  :named @kick_partial_app_2a39b34ef69d720d1741f4febcc0bb30))
; interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ce39e16b8bf09895882542d44037788d @u1 @u2))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.2))
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ce39e16b8bf09895882542d44037788d @u1 @u2)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d))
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
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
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
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Pervasives.Native.fst@tok @u0 @u1)
     (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1))
    :pattern ((FStar.Pervasives.Native.fst@tok @u0 @u1))
    :qid function_token_typing_FStar.Pervasives.Native.fst))
  :named function_token_typing_FStar.Pervasives.Native.fst))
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
; kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d))
  :named kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d))
; Lemma: Pulse.Lib.Slice.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.Slice.pts_to_timeless; Namespace Pulse.Lib.Slice
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Slice.slice @x0))
      (HasType @x2 PulseCore.FractionalPermission.perm)
      (HasType @x3 (FStar.Seq.Base.seq U_zero @x0)))
     ;; def=Pulse.Lib.Slice.fsti(41,10-41,36); use=Pulse.Lib.Slice.fsti(41,10-41,36)
     (Valid
      ;; def=Pulse.Lib.Slice.fsti(41,10-41,36); use=Pulse.Lib.Slice.fsti(41,10-41,36)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Slice.pts_to @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Slice.pts_to @x0 @x1 @x2 @x3)))
    :qid lemma_Pulse.Lib.Slice.pts_to_timeless))
  :named lemma_Pulse.Lib.Slice.pts_to_timeless))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4)
       (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4))
      :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Pervasives.Native.fst.1))
    :pattern ((FStar.Pervasives.Native.fst@tok @u0 @u1))
    :qid token_correspondence_FStar.Pervasives.Native.fst))
  :named token_correspondence_FStar.Pervasives.Native.fst))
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
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Slice.pts_to; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(28,4-28,10); use=Pulse.Lib.Slice.fsti(28,4-28,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Slice.slice @x0))
      (HasType @x2 PulseCore.FractionalPermission.perm)
      (HasType @x3 (FStar.Seq.Base.seq U_zero @x0)))
     (HasType (Pulse.Lib.Slice.pts_to @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Slice.pts_to @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Slice.pts_to))
  :named typing_Pulse.Lib.Slice.pts_to))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a1ce147c8992137c0360572bb799a9e0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(30,44-30,46); use=Pulse.Lib.Slice.Util.fst(30,44-30,46)
      (=
       (FStar.SizeT.v @x2)
       (FStar.Seq.Base.length
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; haseq for Tm_refine_a1ce147c8992137c0360572bb799a9e0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1))))
    :qid haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i))))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v2
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;             (FStar.SizeT.v i)
;             (FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2))))
;   (_fret: Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2)) /\
;   Pulse.Lib.Slice.pts_to (FStar.Pervasives.Native.fst _fret)
;     (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i)) ==
;   Pulse.Lib.Slice.pts_to (FStar.Pervasives.Native.fst _fret) v1
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x3 @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (BoxInt 0)
           (FStar.SizeT.v @x3)))))
       (HasType
        @x7
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (FStar.SizeT.v @x3)
           (Prims.op_Addition
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
       (HasType
        @x8
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0))))
      ;; def=Pulse.Lib.Slice.Util.fst(30,32-42,13); use=Pulse.Lib.Slice.Util.fst(29,39-42,13)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(42,4-42,13)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(42,4-42,13)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(161,22-161,27)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Seq.Base.append
              U_zero
              @x0
              (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
              (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))))
       ;; def=Pulse.Lib.Slice.Util.fst(30,32-42,13); use=Pulse.Lib.Slice.Util.fst(29,39-42,13)
       (or
        label_3
        ;; def=Pulse.Lib.Slice.Util.fst(30,32-42,13); use=Pulse.Lib.Slice.Util.fst(29,39-42,13)
        (=
         (Pulse.Lib.Slice.pts_to
          @x0
          (FStar.Pervasives.Native.fst
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8)
          @x2
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (BoxInt 0)
           (FStar.SizeT.v @x3)))
         (Pulse.Lib.Slice.pts_to
          @x0
          (FStar.Pervasives.Native.fst
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8)
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.append_split, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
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
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a1ce147c8992137c0360572bb799a9e0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(30,44-30,46); use=Pulse.Lib.Slice.Util.fst(30,44-30,46)
      (=
       (FStar.SizeT.v @x2)
       (FStar.Seq.Base.length
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; haseq for Tm_refine_a1ce147c8992137c0360572bb799a9e0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1))))
    :qid haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i))))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v2
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;             (FStar.SizeT.v i)
;             (FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2))))
;   (_fret: Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t).
;   FStar.SizeT.v i <= FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2) &&
;   FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2) <=
;   FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2) /\
;   Pulse.Lib.Slice.pts_to (FStar.Pervasives.Native.snd _fret)
;     (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;         (FStar.SizeT.v i)
;         (FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2))) ==
;   Pulse.Lib.Slice.pts_to (FStar.Pervasives.Native.snd _fret) v2
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x3 @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (BoxInt 0)
           (FStar.SizeT.v @x3)))))
       (HasType
        @x7
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (FStar.SizeT.v @x3)
           (Prims.op_Addition
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
       (HasType
        @x8
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0))))
      ;; def=Pulse.Lib.Slice.Util.fst(29,39-42,13); use=Pulse.Lib.Slice.Util.fst(29,39-42,13)
      (and
       (or
        label_1
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
       ;; def=Pulse.Lib.Slice.Util.fst(29,39-42,13); use=Pulse.Lib.Slice.Util.fst(29,39-42,13)
       (or
        label_3
        ;; def=Pulse.Lib.Slice.Util.fst(29,39-42,13); use=Pulse.Lib.Slice.Util.fst(29,39-42,13)
        (=
         (Pulse.Lib.Slice.pts_to
          @x0
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8)
          @x2
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (FStar.SizeT.v @x3)
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Seq.Base.append
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))
         (Pulse.Lib.Slice.pts_to
          @x0
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8)
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.append_split, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a1ce147c8992137c0360572bb799a9e0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(30,44-30,46); use=Pulse.Lib.Slice.Util.fst(30,44-30,46)
      (=
       (FStar.SizeT.v @x2)
       (FStar.Seq.Base.length
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; haseq for Tm_refine_a1ce147c8992137c0360572bb799a9e0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1))))
    :qid haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i)))).
;   FStar.Seq.Base.equal v2
;     (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;         (FStar.SizeT.v i)
;         (FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2))
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(41,2-41,100): check_assert
; @Pulse.Lib.Slice.Util.fst(41,2-41,100): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): check_assert
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(40,2-42,14): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x3 @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
           (BoxInt 0)
           (FStar.SizeT.v @x3))))))
      ;; def=Pulse.Lib.Slice.Util.fst(30,32-41,98); use=Pulse.Lib.Slice.Util.fst(30,28-41,98)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(30,32-41,98); use=Pulse.Lib.Slice.Util.fst(30,28-41,98)
       (Valid
        ;; def=Pulse.Lib.Slice.Util.fst(30,32-41,98); use=Pulse.Lib.Slice.Util.fst(30,28-41,98)
        (FStar.Seq.Base.equal
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
         (FStar.Seq.Base.slice
          U_zero
          @x0
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
          (FStar.SizeT.v @x3)
          (Prims.op_Addition
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.append_split, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a1ce147c8992137c0360572bb799a9e0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_kinding_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(30,44-30,46); use=Pulse.Lib.Slice.Util.fst(30,44-30,46)
      (=
       (FStar.SizeT.v @x2)
       (FStar.Seq.Base.length
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named refinement_interpretation_Tm_refine_a1ce147c8992137c0360572bb799a9e0))
; haseq for Tm_refine_a1ce147c8992137c0360572bb799a9e0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(30,4-30,63); use=Pulse.Lib.Slice.Util.fst(30,4-30,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x0 @x1))))
    :qid haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
  :named haseqTm_refine_a1ce147c8992137c0360572bb799a9e0))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Ghost.erased (FStar.Seq.Base.seq t)).
;   FStar.Seq.Base.equal v1 (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i))
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): check_assert
; @Pulse.Lib.Slice.Util.fst(40,2-40,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(40,2-42,14): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.append_split] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_a1ce147c8992137c0360572bb799a9e0 @x3 @x0))
       (HasType @x5 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0))))
      ;; def=Pulse.Lib.Slice.Util.fst(30,32-40,68); use=Pulse.Lib.Slice.Util.fst(30,28-40,68)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(30,32-40,68); use=Pulse.Lib.Slice.Util.fst(30,28-40,68)
       (Valid
        ;; def=Pulse.Lib.Slice.Util.fst(30,32-40,68); use=Pulse.Lib.Slice.Util.fst(30,28-40,68)
        (FStar.Seq.Base.equal
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
         (FStar.Seq.Base.slice
          U_zero
          @x0
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
          (BoxInt 0)
          (FStar.SizeT.v @x3))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.append_split, 7)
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
(declare-fun Tm_refine_4c98d24852b080c1b962ade41d56cf04 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(74,101-74,103); use=Pulse.Lib.Slice.Util.fst(74,101-74,103)
      (<=
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; haseq for Tm_refine_4c98d24852b080c1b962ade41d56cf04
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1))))
    :qid haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__: Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t)
;   (s1: Pulse.Lib.Slice.slice t)
;   (s2: Pulse.Lib.Slice.slice t).
;   __ == (s1, s2) ==>
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(78,4-83,24): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.split_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x3 @x0))
       (HasType
        @x5
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0)))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 (Pulse.Lib.Slice.slice @x0))
       ;; def=Pulse.Lib.Slice.Util.fst(78,10-78,23); use=Pulse.Lib.Slice.Util.fst(78,10-78,23)
       (=
        @x5
        (FStar.Pervasives.Native.Mktuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0)
         @x6
         @x7)))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(79,19-80,24)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(79,33-79,34)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(79,33-79,34)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(79,19-79,24)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.split_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4c98d24852b080c1b962ade41d56cf04 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(74,101-74,103); use=Pulse.Lib.Slice.Util.fst(74,101-74,103)
      (<=
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; haseq for Tm_refine_4c98d24852b080c1b962ade41d56cf04
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1))))
    :qid haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i <= FStar.Seq.Base.length v}).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==>
;   0 <= FStar.SizeT.v i /\ FStar.SizeT.v i <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(85,2-85,28): check_return
; @Pulse.Lib.Slice.Util.fst(85,2-85,28): Tm_Return
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.split_trade] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x3 @x0))
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(85,24-85,25)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(85,24-85,25)
        (FStar.SizeT.fits (FStar.SizeT.v @x3))))
      ;; def=FStar.Seq.Properties.fsti(59,46-59,71); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
      (and
       ;; def=FStar.Seq.Properties.fsti(59,47-59,53); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
       (or
        label_1
        ;; def=FStar.Seq.Properties.fsti(59,47-59,53); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
        (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.SizeT.v @x3))))
       ;; def=FStar.Seq.Properties.fsti(59,57-59,70); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
       (or
        label_2
        ;; def=FStar.Seq.Properties.fsti(59,57-59,70); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
        (<=
         (BoxInt_proj_0 (FStar.SizeT.v @x3))
         (BoxInt_proj_0
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.split_trade, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted function symbol for impure function
(declare-fun FStar.Seq.Properties.lemma_split (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.split (Universe Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
(declare-fun Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d (Universe Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Seq.Properties.split
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
     (FStar.Pervasives.Native.Mktuple2
      @u0
      @u0
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) @x3)
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (FStar.Seq.Base.length @u0 @x1 @x2))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.split))
  :named equation_FStar.Seq.Properties.split))
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
; haseq for Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2))))
    :qid haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Properties.fsti(56,38-56,44)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Properties.fsti(56,48-56,61)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (HasType
      (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.split))
  :named typing_FStar.Seq.Properties.split))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4c98d24852b080c1b962ade41d56cf04 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(74,101-74,103); use=Pulse.Lib.Slice.Util.fst(74,101-74,103)
      (<=
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; haseq for Tm_refine_4c98d24852b080c1b962ade41d56cf04
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1))))
    :qid haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
(declare-fun Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Properties.fsti(60,11-60,60); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
      (=
       (FStar.Seq.Base.append
        U_zero
        @x2
        (FStar.Pervasives.Native.fst
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4)))
        (FStar.Pervasives.Native.snd
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4))))
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; haseq for Tm_refine_259e7a2bf52ae832554e6dd26ddd2177
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2))))
    :qid haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
(declare-fun Tm_refine_56f8c34ef6e216b63259337062069dc4 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
      (=
       @x2
       (FStar.Seq.Properties.lemma_split
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
        (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; haseq for Tm_refine_56f8c34ef6e216b63259337062069dc4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
  :named haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__:
;   _:
;   Prims.unit
;     { FStar.Seq.Base.append (FStar.Pervasives.Native.fst (FStar.Seq.Properties.split v
;                 (FStar.SizeT.v i)))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.split v (FStar.SizeT.v i))) ==
;       v }) (__: Prims.squash (__ == FStar.Seq.Properties.lemma_split v (FStar.SizeT.v i)))
;   (s': Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t) (s1: Pulse.Lib.Slice.slice t)
;   (s2: Pulse.Lib.Slice.slice t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p s' (s1, s2))).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(89,25-89,50): core_check_term
; @Pulse.Lib.Slice.Util.fst(89,6-89,59): check_assert
; @Pulse.Lib.Slice.Util.fst(89,6-89,59): Tm_ProofHintWithBinders
; check_match
; @Pulse.Lib.Slice.Util.fst(87,2-97,3): Tm_Match
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.split_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x3 @x0))
       (HasType @x5 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x4 @x3))
       (HasType @x6 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x5 @x0 @x4 @x3))
       (HasType
        @x7
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0)))
       (HasType @x8 (Pulse.Lib.Slice.slice @x0))
       (HasType @x9 (Pulse.Lib.Slice.slice @x0))
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0))
          @x7
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8
           @x9)))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(161,22-162,27)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(89,11-89,13)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(89,11-89,13)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(161,22-161,27)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.split_trade, 3)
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
(declare-fun Tm_refine_4c98d24852b080c1b962ade41d56cf04 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(74,101-74,103); use=Pulse.Lib.Slice.Util.fst(74,101-74,103)
      (<=
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; haseq for Tm_refine_4c98d24852b080c1b962ade41d56cf04
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1))))
    :qid haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
(declare-fun Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Properties.fsti(60,11-60,60); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
      (=
       (FStar.Seq.Base.append
        U_zero
        @x2
        (FStar.Pervasives.Native.fst
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4)))
        (FStar.Pervasives.Native.snd
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4))))
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; haseq for Tm_refine_259e7a2bf52ae832554e6dd26ddd2177
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2))))
    :qid haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
(declare-fun Tm_refine_56f8c34ef6e216b63259337062069dc4 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
      (=
       @x2
       (FStar.Seq.Properties.lemma_split
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
        (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; haseq for Tm_refine_56f8c34ef6e216b63259337062069dc4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
  :named haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__:
;   _:
;   Prims.unit
;     { FStar.Seq.Base.append (FStar.Pervasives.Native.fst (FStar.Seq.Properties.split v
;                 (FStar.SizeT.v i)))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.split v (FStar.SizeT.v i))) ==
;       v }) (__: Prims.squash (__ == FStar.Seq.Properties.lemma_split v (FStar.SizeT.v i)))
;   (s': Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t) (s1: Pulse.Lib.Slice.slice t)
;   (s2: Pulse.Lib.Slice.slice t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p s' (s1, s2))) (__: Prims.unit)
;   (_: Prims.unit).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Trade.fsti(64,47-64,61): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): check_bind
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(90,6-95,14): check_bind
; @Pulse.Lib.Slice.Util.fst(90,6-95,14): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(89,6-89,59): check_assert
; @Pulse.Lib.Slice.Util.fst(89,6-89,59): Tm_ProofHintWithBinders
; check_match
; @Pulse.Lib.Slice.Util.fst(87,2-97,3): Tm_Match
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.split_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x3 @x0))
       (HasType @x5 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x4 @x3))
       (HasType @x6 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x5 @x0 @x4 @x3))
       (HasType
        @x7
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0)))
       (HasType @x8 (Pulse.Lib.Slice.slice @x0))
       (HasType @x9 (Pulse.Lib.Slice.slice @x0))
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0))
          @x7
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8
           @x9))))
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.split_trade, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4c98d24852b080c1b962ade41d56cf04 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(74,101-74,103); use=Pulse.Lib.Slice.Util.fst(74,101-74,103)
      (<=
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; haseq for Tm_refine_4c98d24852b080c1b962ade41d56cf04
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1))))
    :qid haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
(declare-fun Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Properties.fsti(60,11-60,60); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
      (=
       (FStar.Seq.Base.append
        U_zero
        @x2
        (FStar.Pervasives.Native.fst
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4)))
        (FStar.Pervasives.Native.snd
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4))))
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; haseq for Tm_refine_259e7a2bf52ae832554e6dd26ddd2177
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2))))
    :qid haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
(declare-fun Tm_refine_56f8c34ef6e216b63259337062069dc4 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
      (=
       @x2
       (FStar.Seq.Properties.lemma_split
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
        (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; haseq for Tm_refine_56f8c34ef6e216b63259337062069dc4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
  :named haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__:
;   _:
;   Prims.unit
;     { FStar.Seq.Base.append (FStar.Pervasives.Native.fst (FStar.Seq.Properties.split v
;                 (FStar.SizeT.v i)))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.split v (FStar.SizeT.v i))) ==
;       v }) (__: Prims.squash (__ == FStar.Seq.Properties.lemma_split v (FStar.SizeT.v i)))
;   (s': Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t) (s1: Pulse.Lib.Slice.slice t)
;   (s2: Pulse.Lib.Slice.slice t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p s' (s1, s2))) (__: Prims.unit)
;   (_: Prims.unit) (_fret: Prims.unit).
;   Pulse.Lib.Slice.pts_to s
;     (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i))
;         (FStar.Seq.Base.slice v (FStar.SizeT.v i) (FStar.Seq.Base.length v))) ==
;   Pulse.Lib.Slice.pts_to s v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.split_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x3 @x0))
       (HasType @x5 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x4 @x3))
       (HasType @x6 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x5 @x0 @x4 @x3))
       (HasType
        @x7
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0)))
       (HasType @x8 (Pulse.Lib.Slice.slice @x0))
       (HasType @x9 (Pulse.Lib.Slice.slice @x0))
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0))
          @x7
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8
           @x9))))
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit))
      ;; def=Pulse.Lib.Slice.Util.fst(74,38-93,22); use=Pulse.Lib.Slice.Util.fst(74,38-93,22)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(74,38-93,22); use=Pulse.Lib.Slice.Util.fst(74,38-93,22)
       (=
        (Pulse.Lib.Slice.pts_to
         @x0
         @x1
         @x2
         (FStar.Seq.Base.append
          U_zero
          @x0
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (BoxInt 0)
           (FStar.SizeT.v @x3))
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x3)
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
        (Pulse.Lib.Slice.pts_to
         @x0
         @x1
         @x2
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.split_trade, 5)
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
(declare-fun Tm_refine_4c98d24852b080c1b962ade41d56cf04 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(74,101-74,103); use=Pulse.Lib.Slice.Util.fst(74,101-74,103)
      (<=
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; haseq for Tm_refine_4c98d24852b080c1b962ade41d56cf04
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1))))
    :qid haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
(declare-fun Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Properties.fsti(60,11-60,60); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
      (=
       (FStar.Seq.Base.append
        U_zero
        @x2
        (FStar.Pervasives.Native.fst
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4)))
        (FStar.Pervasives.Native.snd
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4))))
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; haseq for Tm_refine_259e7a2bf52ae832554e6dd26ddd2177
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2))))
    :qid haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
(declare-fun Tm_refine_56f8c34ef6e216b63259337062069dc4 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
      (=
       @x2
       (FStar.Seq.Properties.lemma_split
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
        (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; haseq for Tm_refine_56f8c34ef6e216b63259337062069dc4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
  :named haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__:
;   _:
;   Prims.unit
;     { FStar.Seq.Base.append (FStar.Pervasives.Native.fst (FStar.Seq.Properties.split v
;                 (FStar.SizeT.v i)))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.split v (FStar.SizeT.v i))) ==
;       v }) (__: Prims.squash (__ == FStar.Seq.Properties.lemma_split v (FStar.SizeT.v i)))
;   (s': Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t) (s1: Pulse.Lib.Slice.slice t)
;   (s2: Pulse.Lib.Slice.slice t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p s' (s1, s2))) (__: Prims.unit)
;   (_: Prims.unit).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): check_bind
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(90,6-95,14): check_bind
; @Pulse.Lib.Slice.Util.fst(90,6-95,14): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(89,6-89,59): check_assert
; @Pulse.Lib.Slice.Util.fst(89,6-89,59): Tm_ProofHintWithBinders
; check_match
; @Pulse.Lib.Slice.Util.fst(87,2-97,3): Tm_Match
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.split_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x3 @x0))
       (HasType @x5 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x4 @x3))
       (HasType @x6 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x5 @x0 @x4 @x3))
       (HasType
        @x7
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0)))
       (HasType @x8 (Pulse.Lib.Slice.slice @x0))
       (HasType @x9 (Pulse.Lib.Slice.slice @x0))
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0))
          @x7
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8
           @x9))))
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.split_trade, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_ghost (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Slice.is_split (Term Term Term Term) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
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
; Lemma: Pulse.Lib.Slice.is_split_timeless
;;; Fact-ids: Name Pulse.Lib.Slice.is_split_timeless; Namespace Pulse.Lib.Slice
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Slice.slice @x0))
      (HasType @x2 (Pulse.Lib.Slice.slice @x0))
      (HasType @x3 (Pulse.Lib.Slice.slice @x0)))
     ;; def=Pulse.Lib.Slice.fsti(152,10-152,44); use=Pulse.Lib.Slice.fsti(152,10-152,44)
     (Valid
      ;; def=Pulse.Lib.Slice.fsti(152,10-152,44); use=Pulse.Lib.Slice.fsti(152,10-152,44)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Slice.is_split @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Slice.is_split @x0 @x1 @x2 @x3)))
    :qid lemma_Pulse.Lib.Slice.is_split_timeless))
  :named lemma_Pulse.Lib.Slice.is_split_timeless))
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
;;; Fact-ids: Name Pulse.Lib.Slice.is_split; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(149,4-149,12); use=Pulse.Lib.Slice.fsti(149,4-149,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Slice.slice @x0))
      (HasType @x2 (Pulse.Lib.Slice.slice @x0))
      (HasType @x3 (Pulse.Lib.Slice.slice @x0)))
     (HasType (Pulse.Lib.Slice.is_split @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Slice.is_split @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Slice.is_split))
  :named typing_Pulse.Lib.Slice.is_split))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4c98d24852b080c1b962ade41d56cf04 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_kinding_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x3)))
      ;; def=Pulse.Lib.Slice.Util.fst(74,101-74,103); use=Pulse.Lib.Slice.Util.fst(74,101-74,103)
      (<=
       (BoxInt_proj_0 (FStar.SizeT.v @x2))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x3
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named refinement_interpretation_Tm_refine_4c98d24852b080c1b962ade41d56cf04))
; haseq for Tm_refine_4c98d24852b080c1b962ade41d56cf04
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,62-74,119); use=Pulse.Lib.Slice.Util.fst(74,62-74,119)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x0 @x1))))
    :qid haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
  :named haseqTm_refine_4c98d24852b080c1b962ade41d56cf04))
(declare-fun Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_kinding_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Properties.fsti(60,11-60,60); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
      (=
       (FStar.Seq.Base.append
        U_zero
        @x2
        (FStar.Pervasives.Native.fst
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4)))
        (FStar.Pervasives.Native.snd
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split
          U_zero
          @x2
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3)
          (FStar.SizeT.v @x4))))
       (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named refinement_interpretation_Tm_refine_259e7a2bf52ae832554e6dd26ddd2177))
; haseq for Tm_refine_259e7a2bf52ae832554e6dd26ddd2177
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(85,6-85,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x1 @x2))))
    :qid haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
  :named haseqTm_refine_259e7a2bf52ae832554e6dd26ddd2177))
(declare-fun Tm_refine_56f8c34ef6e216b63259337062069dc4 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_kinding_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
      (=
       @x2
       (FStar.Seq.Properties.lemma_split
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)
        (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
  :named refinement_interpretation_Tm_refine_56f8c34ef6e216b63259337062069dc4))
; haseq for Tm_refine_56f8c34ef6e216b63259337062069dc4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(74,89-85,27); use=Pulse.Lib.Slice.Util.fst(74,85-85,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_56f8c34ef6e216b63259337062069dc4))
  :named haseqTm_refine_56f8c34ef6e216b63259337062069dc4))

(declare-fun Tm_abs_7adc7002d05825a7056bfc33aff82401 (Term Term Term Term) Term)
; typing_Tm_abs_7adc7002d05825a7056bfc33aff82401
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(90,53-90,59); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7adc7002d05825a7056bfc33aff82401 @x0 @x1 @x2 @x3)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_7adc7002d05825a7056bfc33aff82401 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_7adc7002d05825a7056bfc33aff82401))
  :named typing_Tm_abs_7adc7002d05825a7056bfc33aff82401))
; interpretation_Tm_abs_7adc7002d05825a7056bfc33aff82401
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(90,53-90,59); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_7adc7002d05825a7056bfc33aff82401 @x1 @x2 @x3 @x4) @x0)
     (Pulse.Lib.Slice.pts_to
      @x1
      @x2
      @x3
      (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x4)))
    :pattern ((ApplyTT (Tm_abs_7adc7002d05825a7056bfc33aff82401 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_7adc7002d05825a7056bfc33aff82401))
  :named interpretation_Tm_abs_7adc7002d05825a7056bfc33aff82401))
; _: unit   -> ghost fn        requires          S.is_split s s1 s2 **          S.pts_to s1 (Seq.Base.slice v 0 (SZ.v i)) **          S.pts_to s2 (Seq.Base.slice v (SZ.v i) (Seq.Base.length v))        ensures S.pts_to s v
(declare-fun Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786 (Term Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(28,33-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786 @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786 @x0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786))
  :named kinding_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(28,33-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786))
  :named Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786))
; interpretation_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(28,33-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=Pulse.Class.Introducable.fst(28,33-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 Prims.unit)
         (HasType
          (ApplyTT @x0 @x8)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Slice.is_split @x1 @x2 @x3 @x4)
            (Pulse.Lib.Core.op_Star_Star
             (Pulse.Lib.Slice.pts_to
              @x1
              @x3
              @x5
              (FStar.Seq.Base.slice
               U_zero
               @x1
               (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x6)
               (BoxInt 0)
               (FStar.SizeT.v @x7)))
             (Pulse.Lib.Slice.pts_to
              @x1
              @x4
              @x5
              (FStar.Seq.Base.slice
               U_zero
               @x1
               (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x6)
               (FStar.SizeT.v @x7)
               (FStar.Seq.Base.length
                U_zero
                @x1
                (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x6))))))
           (Tm_abs_7adc7002d05825a7056bfc33aff82401 @x1 @x2 @x5 @x6))))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786))
  :named Pulse.Lib.Slice.Util_interpretation_Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786))
; __: unit -> _: unit   -> ghost fn        requires          S.is_split s s1 s2 **          S.pts_to s1 (Seq.Base.slice v 0 (SZ.v i)) **          S.pts_to s2 (Seq.Base.slice v (SZ.v i) (Seq.Base.length v))        ensures S.pts_to s v
(declare-fun Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb (Term Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb @x0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb))
  :named kinding_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb))
  :named Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb))
; interpretation_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb
;;; Fact-ids: 
(assert
 (! (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 Prims.unit)
         (HasType
          (ApplyTT @x0 @x8)
          (Tm_arrow_0cc6cb01d26e1e1a25e8d5c4d2c58786 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb))
  :named Pulse.Lib.Slice.Util_interpretation_Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb))
; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t) {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__:
;   _:
;   Prims.unit
;     { FStar.Seq.Base.append (FStar.Pervasives.Native.fst (FStar.Seq.Properties.split v
;                 (FStar.SizeT.v i)))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.split v (FStar.SizeT.v i))) ==
;       v }) (__: Prims.squash (__ == FStar.Seq.Properties.lemma_split v (FStar.SizeT.v i)))
;   (s': Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t) (s1: Pulse.Lib.Slice.slice t)
;   (s2: Pulse.Lib.Slice.slice t)
;   (branch equality: Prims.squash (Pulse.Lib.Core.rewrites_to_p s' (s1, s2)))
;   (k:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires
;              Pulse.Lib.Slice.is_split s s1 s2 **
;              Pulse.Lib.Slice.pts_to s1 (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i)) **
;              Pulse.Lib.Slice.pts_to s2
;                (FStar.Seq.Base.slice v (FStar.SizeT.v i) (FStar.Seq.Base.length v))
;            ensures Pulse.Lib.Slice.pts_to s v)).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): st
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): Tm_ST
; @Pulse.Lib.Slice.Util.fst(90,6-95,14): check_bind
; @Pulse.Lib.Slice.Util.fst(90,6-95,14): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): check_bind
; @Pulse.Lib.Slice.Util.fst(90,6-94,7): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(90,6-95,14): check_bind
; @Pulse.Lib.Slice.Util.fst(90,6-95,14): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(89,6-89,59): check_assert
; @Pulse.Lib.Slice.Util.fst(89,6-89,59): Tm_ProofHintWithBinders
; check_match
; @Pulse.Lib.Slice.Util.fst(87,2-97,3): Tm_Match
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(85,29-97,3): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): check_bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(85,2-97,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.split_trade] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_4c98d24852b080c1b962ade41d56cf04 @x3 @x0))
       (HasType @x5 (Tm_refine_259e7a2bf52ae832554e6dd26ddd2177 @x0 @x4 @x3))
       (HasType @x6 (Tm_refine_56f8c34ef6e216b63259337062069dc4 @x5 @x0 @x4 @x3))
       (HasType
        @x7
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         (Pulse.Lib.Slice.slice @x0)
         (Pulse.Lib.Slice.slice @x0)))
       (HasType @x8 (Pulse.Lib.Slice.slice @x0))
       (HasType @x9 (Pulse.Lib.Slice.slice @x0))
       (HasType
        @x10
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0))
          @x7
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           @x8
           @x9))))
       (HasType @x11 (Tm_arrow_b805d74f6e1134d9bf7d4b983cf7f2fb @x0 @x1 @x8 @x9 @x2 @x4 @x3)))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(161,22-162,27)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(86,13-86,22)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(86,13-86,22)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(161,22-161,27)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.split_trade, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_18e326840eadd69fd6a74e90a2a30c90 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(101,31-101,33); use=Pulse.Lib.Slice.Util.fst(101,31-101,33)
      (= (FStar.SizeT.v @x2) (FStar.Seq.Base.length U_zero @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; haseq for Tm_refine_18e326840eadd69fd6a74e90a2a30c90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1))))
    :qid haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Seq.Base.seq t {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Seq.Base.seq t).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==>
;   0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2)
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(112,9-112,70): core_check_term
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): check_assert
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(112,2-114,19): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_append_split] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x3 @x0))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(112,65-112,66)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(112,65-112,66)
        (FStar.SizeT.fits (FStar.SizeT.v @x3))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(112,34-112,39)
      (and
       (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x4 @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_append_split, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_18e326840eadd69fd6a74e90a2a30c90 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(101,31-101,33); use=Pulse.Lib.Slice.Util.fst(101,31-101,33)
      (= (FStar.SizeT.v @x2) (FStar.Seq.Base.length U_zero @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; haseq for Tm_refine_18e326840eadd69fd6a74e90a2a30c90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1))))
    :qid haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Seq.Base.seq t {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Seq.Base.seq t)
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i)))).
;   FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2 >= 0 /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2 &&
;   FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2 <=
;   FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2)
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(113,9-113,100): core_check_term
; @Pulse.Lib.Slice.Util.fst(113,2-113,100): check_assert
; @Pulse.Lib.Slice.Util.fst(113,2-113,100): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): check_assert
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(112,2-114,19): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x3 @x0))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          @x4
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (BoxInt 0)
           (FStar.SizeT.v @x3))))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(113,30-113,39)
      (and
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
        (>=
         (BoxInt_proj_0
          (Prims.op_Addition
           (FStar.Seq.Base.length U_zero @x0 @x4)
           (FStar.Seq.Base.length U_zero @x0 @x5)))
         (BoxInt_proj_0 (BoxInt 0))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (Prims.op_Addition
           (FStar.Seq.Base.length U_zero @x0 @x4)
           (FStar.Seq.Base.length U_zero @x0 @x5)))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (Prims.op_Addition
           (FStar.Seq.Base.length U_zero @x0 @x4)
           (FStar.Seq.Base.length U_zero @x0 @x5))
          (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x4 @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_append_split, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_18e326840eadd69fd6a74e90a2a30c90 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(101,31-101,33); use=Pulse.Lib.Slice.Util.fst(101,31-101,33)
      (= (FStar.SizeT.v @x2) (FStar.Seq.Base.length U_zero @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; haseq for Tm_refine_18e326840eadd69fd6a74e90a2a30c90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1))))
    :qid haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Seq.Base.seq t {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Seq.Base.seq t)
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i))))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v2
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;             (FStar.SizeT.v i)
;             (FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2)))).
;   FStar.SizeT.v i <= FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2)
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(114,2-114,15): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(114,2-114,19): st
; @Pulse.Lib.Slice.Util.fst(114,2-114,19): Tm_ST
; @Pulse.Lib.Slice.Util.fst(114,2-114,19): Tm_Return
; @Pulse.Lib.Slice.Util.fst(113,2-113,100): check_assert
; @Pulse.Lib.Slice.Util.fst(113,2-113,100): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): check_assert
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(112,2-114,19): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x3 @x0))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          @x4
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (BoxInt 0)
           (FStar.SizeT.v @x3)))))
       (HasType
        @x7
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          @x5
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (FStar.SizeT.v @x3)
           (Prims.op_Addition
            (FStar.Seq.Base.length U_zero @x0 @x4)
            (FStar.Seq.Base.length U_zero @x0 @x5)))))))
      ;; def=Pulse.Lib.Slice.fsti(167,43-167,45); use=Pulse.Lib.Slice.Util.fst(114,4-114,15)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.fsti(167,43-167,45); use=Pulse.Lib.Slice.Util.fst(114,4-114,15)
       (<=
        (BoxInt_proj_0 (FStar.SizeT.v @x3))
        (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x4 @x5))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_append_split, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_18e326840eadd69fd6a74e90a2a30c90 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(101,31-101,33); use=Pulse.Lib.Slice.Util.fst(101,31-101,33)
      (= (FStar.SizeT.v @x2) (FStar.Seq.Base.length U_zero @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; haseq for Tm_refine_18e326840eadd69fd6a74e90a2a30c90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1))))
    :qid haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Seq.Base.seq t {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Seq.Base.seq t)
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i))))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v2
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;             (FStar.SizeT.v i)
;             (FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2))))
;   (_fret: FStar.Ghost.erased (Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t)).
;   Pulse.Lib.Slice.pts_to (FStar.Pervasives.Native.fst _fret)
;     (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i)) ==
;   Pulse.Lib.Slice.pts_to (FStar.Pervasives.Native.fst _fret) v1
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x3 @x0))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          @x4
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (BoxInt 0)
           (FStar.SizeT.v @x3)))))
       (HasType
        @x7
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          @x5
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (FStar.SizeT.v @x3)
           (Prims.op_Addition
            (FStar.Seq.Base.length U_zero @x0 @x4)
            (FStar.Seq.Base.length U_zero @x0 @x5))))))
       (HasType
        @x8
        (FStar.Ghost.erased
         U_zero
         (FStar.Pervasives.Native.tuple2
          U_zero
          U_zero
          (Pulse.Lib.Slice.slice @x0)
          (Pulse.Lib.Slice.slice @x0)))))
      ;; def=Pulse.Lib.Slice.Util.fst(103,21-114,19); use=Pulse.Lib.Slice.Util.fst(100,51-114,19)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(103,21-114,19); use=Pulse.Lib.Slice.Util.fst(100,51-114,19)
       (=
        (Pulse.Lib.Slice.pts_to
         @x0
         (FStar.Pervasives.Native.fst
          U_zero
          U_zero
          (Pulse.Lib.Slice.slice @x0)
          (Pulse.Lib.Slice.slice @x0)
          (FStar.Ghost.reveal
           U_zero
           (FStar.Pervasives.Native.tuple2
            U_zero
            U_zero
            (Pulse.Lib.Slice.slice @x0)
            (Pulse.Lib.Slice.slice @x0))
           @x8))
         @x2
         (FStar.Seq.Base.slice
          U_zero
          @x0
          (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
          (BoxInt 0)
          (FStar.SizeT.v @x3)))
        (Pulse.Lib.Slice.pts_to
         @x0
         (FStar.Pervasives.Native.fst
          U_zero
          U_zero
          (Pulse.Lib.Slice.slice @x0)
          (Pulse.Lib.Slice.slice @x0)
          (FStar.Ghost.reveal
           U_zero
           (FStar.Pervasives.Native.tuple2
            U_zero
            U_zero
            (Pulse.Lib.Slice.slice @x0)
            (Pulse.Lib.Slice.slice @x0))
           @x8))
         @x2
         @x4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_append_split, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_18e326840eadd69fd6a74e90a2a30c90 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(101,31-101,33); use=Pulse.Lib.Slice.Util.fst(101,31-101,33)
      (= (FStar.SizeT.v @x2) (FStar.Seq.Base.length U_zero @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; haseq for Tm_refine_18e326840eadd69fd6a74e90a2a30c90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1))))
    :qid haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Seq.Base.seq t {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Seq.Base.seq t)
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i))))
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v2
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;             (FStar.SizeT.v i)
;             (FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2))))
;   (_fret: FStar.Ghost.erased (Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t)).
;   FStar.SizeT.v i <= FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2) &&
;   FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2) <=
;   FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2) /\
;   Pulse.Lib.Slice.pts_to (FStar.Pervasives.Native.snd _fret)
;     (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;         (FStar.SizeT.v i)
;         (FStar.Seq.Base.length (FStar.Seq.Base.append v1 v2))) ==
;   Pulse.Lib.Slice.pts_to (FStar.Pervasives.Native.snd _fret) v2
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x3 @x0))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          @x4
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (BoxInt 0)
           (FStar.SizeT.v @x3)))))
       (HasType
        @x7
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          @x5
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (FStar.SizeT.v @x3)
           (Prims.op_Addition
            (FStar.Seq.Base.length U_zero @x0 @x4)
            (FStar.Seq.Base.length U_zero @x0 @x5))))))
       (HasType
        @x8
        (FStar.Ghost.erased
         U_zero
         (FStar.Pervasives.Native.tuple2
          U_zero
          U_zero
          (Pulse.Lib.Slice.slice @x0)
          (Pulse.Lib.Slice.slice @x0)))))
      ;; def=Pulse.Lib.Slice.Util.fst(100,51-114,19); use=Pulse.Lib.Slice.Util.fst(100,51-114,19)
      (and
       (or
        label_1
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x4 @x5)))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x4 @x5))
          (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x4 @x5)))))
       ;; def=Pulse.Lib.Slice.Util.fst(100,51-114,19); use=Pulse.Lib.Slice.Util.fst(100,51-114,19)
       (or
        label_3
        ;; def=Pulse.Lib.Slice.Util.fst(100,51-114,19); use=Pulse.Lib.Slice.Util.fst(100,51-114,19)
        (=
         (Pulse.Lib.Slice.pts_to
          @x0
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           (FStar.Ghost.reveal
            U_zero
            (FStar.Pervasives.Native.tuple2
             U_zero
             U_zero
             (Pulse.Lib.Slice.slice @x0)
             (Pulse.Lib.Slice.slice @x0))
            @x8))
          @x2
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (FStar.SizeT.v @x3)
           (FStar.Seq.Base.length U_zero @x0 (FStar.Seq.Base.append U_zero @x0 @x4 @x5))))
         (Pulse.Lib.Slice.pts_to
          @x0
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (Pulse.Lib.Slice.slice @x0)
           (Pulse.Lib.Slice.slice @x0)
           (FStar.Ghost.reveal
            U_zero
            (FStar.Pervasives.Native.tuple2
             U_zero
             U_zero
             (Pulse.Lib.Slice.slice @x0)
             (Pulse.Lib.Slice.slice @x0))
            @x8))
          @x2
          @x5)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_append_split, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_18e326840eadd69fd6a74e90a2a30c90 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(101,31-101,33); use=Pulse.Lib.Slice.Util.fst(101,31-101,33)
      (= (FStar.SizeT.v @x2) (FStar.Seq.Base.length U_zero @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; haseq for Tm_refine_18e326840eadd69fd6a74e90a2a30c90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1))))
    :qid haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Seq.Base.seq t {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Seq.Base.seq t)
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v1
;         (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i)))).
;   FStar.Seq.Base.equal v2
;     (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2)
;         (FStar.SizeT.v i)
;         (FStar.Seq.Base.length v1 + FStar.Seq.Base.length v2))
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(113,2-113,100): check_assert
; @Pulse.Lib.Slice.Util.fst(113,2-113,100): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): check_assert
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(112,2-114,19): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_append_split] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x3 @x0))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType
        @x6
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          @x4
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
           (BoxInt 0)
           (FStar.SizeT.v @x3))))))
      ;; def=Pulse.Lib.Slice.Util.fst(101,19-113,98); use=Pulse.Lib.Slice.Util.fst(101,19-113,98)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(101,19-113,98); use=Pulse.Lib.Slice.Util.fst(101,19-113,98)
       (Valid
        ;; def=Pulse.Lib.Slice.Util.fst(101,19-113,98); use=Pulse.Lib.Slice.Util.fst(101,19-113,98)
        (FStar.Seq.Base.equal
         U_zero
         @x0
         @x5
         (FStar.Seq.Base.slice
          U_zero
          @x0
          (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
          (FStar.SizeT.v @x3)
          (Prims.op_Addition
           (FStar.Seq.Base.length U_zero @x0 @x4)
           (FStar.Seq.Base.length U_zero @x0 @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_append_split, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_18e326840eadd69fd6a74e90a2a30c90 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_kinding_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(101,31-101,33); use=Pulse.Lib.Slice.Util.fst(101,31-101,33)
      (= (FStar.SizeT.v @x2) (FStar.Seq.Base.length U_zero @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named refinement_interpretation_Tm_refine_18e326840eadd69fd6a74e90a2a30c90))
; haseq for Tm_refine_18e326840eadd69fd6a74e90a2a30c90
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(101,4-101,50); use=Pulse.Lib.Slice.Util.fst(101,4-101,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x0 @x1))))
    :qid haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
  :named haseqTm_refine_18e326840eadd69fd6a74e90a2a30c90))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v1: FStar.Seq.Base.seq t {FStar.SizeT.v i == FStar.Seq.Base.length v1})
;   (v2: FStar.Seq.Base.seq t).
;   FStar.Seq.Base.equal v1 (FStar.Seq.Base.slice (FStar.Seq.Base.append v1 v2) 0 (FStar.SizeT.v i))
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): check_assert
; @Pulse.Lib.Slice.Util.fst(112,2-112,70): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(112,2-114,19): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_append_split] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_18e326840eadd69fd6a74e90a2a30c90 @x3 @x0))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0)))
      ;; def=Pulse.Lib.Slice.Util.fst(101,19-112,68); use=Pulse.Lib.Slice.Util.fst(101,19-112,68)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(101,19-112,68); use=Pulse.Lib.Slice.Util.fst(101,19-112,68)
       (Valid
        ;; def=Pulse.Lib.Slice.Util.fst(101,19-112,68); use=Pulse.Lib.Slice.Util.fst(101,19-112,68)
        (FStar.Seq.Base.equal
         U_zero
         @x0
         @x4
         (FStar.Seq.Base.slice
          U_zero
          @x0
          (FStar.Seq.Base.append U_zero @x0 @x4 @x5)
          (BoxInt 0)
          (FStar.SizeT.v @x3))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_append_split, 7)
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
(declare-fun Tm_refine_38f812def0a8822b7eeb3e7675d60395 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(139,100-139,102); use=Pulse.Lib.Slice.Util.fst(139,100-139,102)
      (<= (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; haseq for Tm_refine_38f812def0a8822b7eeb3e7675d60395
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1))))
    :qid haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Seq.Base.seq t {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__: FStar.Ghost.erased (Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t)).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(146,6-147,11): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_split_trade] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x3 @x0))
       (HasType
        @x5
        (FStar.Ghost.erased
         U_zero
         (FStar.Pervasives.Native.tuple2
          U_zero
          U_zero
          (Pulse.Lib.Slice.slice @x0)
          (Pulse.Lib.Slice.slice @x0)))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(144,19-145,24)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(144,33-144,34)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(144,33-144,34)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(144,19-144,24)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.Seq.Base.length U_zero @x0 @x4))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.Seq.Base.length U_zero @x0 @x4))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length U_zero @x0 @x4)
          (FStar.Seq.Base.length U_zero @x0 @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_split_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_38f812def0a8822b7eeb3e7675d60395 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(139,100-139,102); use=Pulse.Lib.Slice.Util.fst(139,100-139,102)
      (<= (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; haseq for Tm_refine_38f812def0a8822b7eeb3e7675d60395
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1))))
    :qid haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Seq.Base.seq t {FStar.SizeT.v i <= FStar.Seq.Base.length v}).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==>
;   0 <= FStar.SizeT.v i /\ FStar.SizeT.v i <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(150,2-150,28): check_return
; @Pulse.Lib.Slice.Util.fst(150,2-150,28): Tm_Return
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): check_bind
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_split_trade] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x3 @x0))
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(150,24-150,25)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(150,24-150,25)
        (FStar.SizeT.fits (FStar.SizeT.v @x3))))
      ;; def=FStar.Seq.Properties.fsti(59,46-59,71); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
      (and
       ;; def=FStar.Seq.Properties.fsti(59,47-59,53); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
       (or
        label_1
        ;; def=FStar.Seq.Properties.fsti(59,47-59,53); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
        (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.SizeT.v @x3))))
       ;; def=FStar.Seq.Properties.fsti(59,57-59,70); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
       (or
        label_2
        ;; def=FStar.Seq.Properties.fsti(59,57-59,70); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
        (<=
         (BoxInt_proj_0 (FStar.SizeT.v @x3))
         (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_split_trade, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_38f812def0a8822b7eeb3e7675d60395 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(139,100-139,102); use=Pulse.Lib.Slice.Util.fst(139,100-139,102)
      (<= (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; haseq for Tm_refine_38f812def0a8822b7eeb3e7675d60395
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1))))
    :qid haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
(declare-fun Tm_refine_7ac067127e1490e95aaa14df00407c36 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ac067127e1490e95aaa14df00407c36))
  :named refinement_kinding_Tm_refine_7ac067127e1490e95aaa14df00407c36))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Properties.fsti(60,11-60,60); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
      (=
       (FStar.Seq.Base.append
        U_zero
        @x2
        (FStar.Pervasives.Native.fst
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split U_zero @x2 @x3 (FStar.SizeT.v @x4)))
        (FStar.Pervasives.Native.snd
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split U_zero @x2 @x3 (FStar.SizeT.v @x4))))
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ac067127e1490e95aaa14df00407c36))
  :named refinement_interpretation_Tm_refine_7ac067127e1490e95aaa14df00407c36))
; haseq for Tm_refine_7ac067127e1490e95aaa14df00407c36
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2))))
    :qid haseqTm_refine_7ac067127e1490e95aaa14df00407c36))
  :named haseqTm_refine_7ac067127e1490e95aaa14df00407c36))
(declare-fun Tm_refine_75cf7007c81daeecc7f922661ad5913c (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named refinement_kinding_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
      (= @x2 (FStar.Seq.Properties.lemma_split U_zero @x3 @x4 (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named refinement_interpretation_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
; haseq for Tm_refine_75cf7007c81daeecc7f922661ad5913c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named haseqTm_refine_75cf7007c81daeecc7f922661ad5913c))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Seq.Base.seq t {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__:
;   _:
;   Prims.unit
;     { FStar.Seq.Base.append (FStar.Pervasives.Native.fst (FStar.Seq.Properties.split v
;                 (FStar.SizeT.v i)))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.split v (FStar.SizeT.v i))) ==
;       v })
;   (__: Prims.squash (__ == FStar.Seq.Properties.lemma_split v (FStar.SizeT.v i))).
;   FStar.SizeT.v i <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(151,11-151,24): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(151,11-151,28): st
; @Pulse.Lib.Slice.Util.fst(151,11-151,28): Tm_ST
; @Pulse.Lib.Slice.Util.fst(150,29-159,8): check_bind
; @Pulse.Lib.Slice.Util.fst(150,29-159,8): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(150,29-159,8): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(150,29-159,8): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): check_bind
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_split_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x3 @x0))
       (HasType @x5 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x4 @x3))
       (HasType @x6 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x5 @x0 @x4 @x3)))
      ;; def=Pulse.Lib.Slice.fsti(167,43-167,45); use=Pulse.Lib.Slice.Util.fst(151,13-151,24)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.fsti(167,43-167,45); use=Pulse.Lib.Slice.Util.fst(151,13-151,24)
       (<=
        (BoxInt_proj_0 (FStar.SizeT.v @x3))
        (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x4)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_split_trade, 3)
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
(declare-fun Tm_refine_38f812def0a8822b7eeb3e7675d60395 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(139,100-139,102); use=Pulse.Lib.Slice.Util.fst(139,100-139,102)
      (<= (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; haseq for Tm_refine_38f812def0a8822b7eeb3e7675d60395
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1))))
    :qid haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
(declare-fun Tm_refine_7ac067127e1490e95aaa14df00407c36 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ac067127e1490e95aaa14df00407c36))
  :named refinement_kinding_Tm_refine_7ac067127e1490e95aaa14df00407c36))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Properties.fsti(60,11-60,60); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
      (=
       (FStar.Seq.Base.append
        U_zero
        @x2
        (FStar.Pervasives.Native.fst
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split U_zero @x2 @x3 (FStar.SizeT.v @x4)))
        (FStar.Pervasives.Native.snd
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split U_zero @x2 @x3 (FStar.SizeT.v @x4))))
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ac067127e1490e95aaa14df00407c36))
  :named refinement_interpretation_Tm_refine_7ac067127e1490e95aaa14df00407c36))
; haseq for Tm_refine_7ac067127e1490e95aaa14df00407c36
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2))))
    :qid haseqTm_refine_7ac067127e1490e95aaa14df00407c36))
  :named haseqTm_refine_7ac067127e1490e95aaa14df00407c36))
(declare-fun Tm_refine_75cf7007c81daeecc7f922661ad5913c (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named refinement_kinding_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
      (= @x2 (FStar.Seq.Properties.lemma_split U_zero @x3 @x4 (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named refinement_interpretation_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
; haseq for Tm_refine_75cf7007c81daeecc7f922661ad5913c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named haseqTm_refine_75cf7007c81daeecc7f922661ad5913c))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (v: FStar.Seq.Base.seq t {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__:
;   _:
;   Prims.unit
;     { FStar.Seq.Base.append (FStar.Pervasives.Native.fst (FStar.Seq.Properties.split v
;                 (FStar.SizeT.v i)))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.split v (FStar.SizeT.v i))) ==
;       v })
;   (__: Prims.squash (__ == FStar.Seq.Properties.lemma_split v (FStar.SizeT.v i)))
;   (s': FStar.Ghost.erased (Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t)).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v i <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(152,25-152,56): core_check_term
; @Pulse.Lib.Slice.Util.fst(152,6-152,71): check_assert
; @Pulse.Lib.Slice.Util.fst(152,6-152,71): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(150,29-159,8): check_bind
; @Pulse.Lib.Slice.Util.fst(150,29-159,8): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(150,29-159,8): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(150,29-159,8): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): check_bind
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(150,2-159,8): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_split_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x3 @x0))
       (HasType @x5 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x4 @x3))
       (HasType @x6 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x5 @x0 @x4 @x3))
       (HasType
        @x7
        (FStar.Ghost.erased
         U_zero
         (FStar.Pervasives.Native.tuple2
          U_zero
          U_zero
          (Pulse.Lib.Slice.slice @x0)
          (Pulse.Lib.Slice.slice @x0)))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(172,29-173,34)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(152,11-152,13)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(152,11-152,13)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(172,29-172,34)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.Seq.Base.length U_zero @x0 @x4))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.Seq.Base.length U_zero @x0 @x4))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length U_zero @x0 @x4)
          (FStar.Seq.Base.length U_zero @x0 @x4))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_split_trade, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_38f812def0a8822b7eeb3e7675d60395 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_kinding_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x3))
      ;; def=Pulse.Lib.Slice.Util.fst(139,100-139,102); use=Pulse.Lib.Slice.Util.fst(139,100-139,102)
      (<= (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named refinement_interpretation_Tm_refine_38f812def0a8822b7eeb3e7675d60395))
; haseq for Tm_refine_38f812def0a8822b7eeb3e7675d60395
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,74-139,118); use=Pulse.Lib.Slice.Util.fst(139,74-139,118)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x0 @x1))))
    :qid haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
  :named haseqTm_refine_38f812def0a8822b7eeb3e7675d60395))
(declare-fun Tm_refine_7ac067127e1490e95aaa14df00407c36 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ac067127e1490e95aaa14df00407c36))
  :named refinement_kinding_Tm_refine_7ac067127e1490e95aaa14df00407c36))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Properties.fsti(60,11-60,60); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
      (=
       (FStar.Seq.Base.append
        U_zero
        @x2
        (FStar.Pervasives.Native.fst
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split U_zero @x2 @x3 (FStar.SizeT.v @x4)))
        (FStar.Pervasives.Native.snd
         U_zero
         U_zero
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Base.seq U_zero @x2)
         (FStar.Seq.Properties.split U_zero @x2 @x3 (FStar.SizeT.v @x4))))
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ac067127e1490e95aaa14df00407c36))
  :named refinement_interpretation_Tm_refine_7ac067127e1490e95aaa14df00407c36))
; haseq for Tm_refine_7ac067127e1490e95aaa14df00407c36
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(59,76-60,61); use=Pulse.Lib.Slice.Util.fst(150,6-150,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x1 @x2))))
    :qid haseqTm_refine_7ac067127e1490e95aaa14df00407c36))
  :named haseqTm_refine_7ac067127e1490e95aaa14df00407c36))
(declare-fun Tm_refine_75cf7007c81daeecc7f922661ad5913c (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named refinement_kinding_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
      (= @x2 (FStar.Seq.Properties.lemma_split U_zero @x3 @x4 (FStar.SizeT.v @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named refinement_interpretation_Tm_refine_75cf7007c81daeecc7f922661ad5913c))
; haseq for Tm_refine_75cf7007c81daeecc7f922661ad5913c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(139,88-150,27); use=Pulse.Lib.Slice.Util.fst(139,88-150,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_75cf7007c81daeecc7f922661ad5913c))
  :named haseqTm_refine_75cf7007c81daeecc7f922661ad5913c))
; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t) (v: FStar.Seq.Base.seq t {FStar.SizeT.v i <= FStar.Seq.Base.length v})
;   (__:
;   _:
;   Prims.unit
;     { FStar.Seq.Base.append (FStar.Pervasives.Native.fst (FStar.Seq.Properties.split v
;                 (FStar.SizeT.v i)))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.split v (FStar.SizeT.v i))) ==
;       v }) (__: Prims.squash (__ == FStar.Seq.Properties.lemma_split v (FStar.SizeT.v i)))
;   (s': FStar.Ghost.erased (Pulse.Lib.Slice.slice t & Pulse.Lib.Slice.slice t)) (__: Prims.unit)
;   (_: Prims.unit) (_fret: Prims.unit).
;   Pulse.Lib.Slice.pts_to s
;     (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i))
;         (FStar.Seq.Base.slice v (FStar.SizeT.v i) (FStar.Seq.Base.length v))) ==
;   Pulse.Lib.Slice.pts_to s v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.ghost_split_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_38f812def0a8822b7eeb3e7675d60395 @x3 @x0))
       (HasType @x5 (Tm_refine_7ac067127e1490e95aaa14df00407c36 @x0 @x4 @x3))
       (HasType @x6 (Tm_refine_75cf7007c81daeecc7f922661ad5913c @x5 @x0 @x4 @x3))
       (HasType
        @x7
        (FStar.Ghost.erased
         U_zero
         (FStar.Pervasives.Native.tuple2
          U_zero
          U_zero
          (Pulse.Lib.Slice.slice @x0)
          (Pulse.Lib.Slice.slice @x0))))
       (HasType @x8 Prims.unit)
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.Slice.Util.fst(139,50-157,34); use=Pulse.Lib.Slice.Util.fst(139,50-157,34)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(139,50-157,34); use=Pulse.Lib.Slice.Util.fst(139,50-157,34)
       (=
        (Pulse.Lib.Slice.pts_to
         @x0
         @x1
         @x2
         (FStar.Seq.Base.append
          U_zero
          @x0
          (FStar.Seq.Base.slice U_zero @x0 @x4 (BoxInt 0) (FStar.SizeT.v @x3))
          (FStar.Seq.Base.slice
           U_zero
           @x0
           @x4
           (FStar.SizeT.v @x3)
           (FStar.Seq.Base.length U_zero @x0 @x4))))
        (Pulse.Lib.Slice.pts_to @x0 @x1 @x2 @x4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.ghost_split_trade, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_f8cdc94c8e43423d12cb19004391c3de (Term Term Term) Term)
; haseq for Tm_refine_f8cdc94c8e43423d12cb19004391c3de
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(185,61-185,131); use=Pulse.Lib.Slice.fsti(185,61-185,131)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x2)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x0 @x1 @x2))))
    :qid haseqTm_refine_f8cdc94c8e43423d12cb19004391c3de))
  :named haseqTm_refine_f8cdc94c8e43423d12cb19004391c3de))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(185,61-185,131); use=Pulse.Lib.Slice.fsti(185,61-185,131)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x4)))
      ;; def=Pulse.Lib.Slice.fsti(185,86-185,102); use=Pulse.Lib.Slice.fsti(185,86-185,102)
      (<= (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.SizeT.v @x3)))
      ;; def=Pulse.Lib.Slice.fsti(185,106-185,128); use=Pulse.Lib.Slice.fsti(185,106-185,128)
      (<=
       (BoxInt_proj_0 (FStar.SizeT.v @x3))
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         @x4
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x4) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f8cdc94c8e43423d12cb19004391c3de))
  :named refinement_interpretation_Tm_refine_f8cdc94c8e43423d12cb19004391c3de))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(185,61-185,131); use=Pulse.Lib.Slice.fsti(185,61-185,131)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8cdc94c8e43423d12cb19004391c3de))
  :named refinement_kinding_Tm_refine_f8cdc94c8e43423d12cb19004391c3de))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (i: FStar.SizeT.t)
;   (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (__: Pulse.Lib.Slice.slice t).
;   (FStar.SizeT.fits (FStar.SizeT.v j) ==>
;     FStar.SizeT.v i <= FStar.SizeT.v j && FStar.SizeT.v j <= FStar.Seq.Base.length v) /\
;   (forall (v': FStar.Seq.Base.seq t).
;       (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;         0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;       FStar.SizeT.v j <= FStar.Seq.Base.length v &&
;       FStar.Seq.Base.length v <= FStar.Seq.Base.length v)
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(167,10-168,12): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0)))
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(167,44-167,48)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(167,44-167,48)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(167,26-167,31)
        (and
         (or
          label_1
          (BoxBool_proj_0 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x2) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 (FStar.Seq.Base.seq U_zero @x0))
          ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(168,50-168,111)
          (and
           (implies
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(168,64-168,72)
            (Valid
             ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(168,64-168,72)
             (FStar.SizeT.fits (FStar.SizeT.v @x2)))
            ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(168,50-168,59)
            (and
             (or label_3 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x2))))
             (or
              label_4
              (BoxBool_proj_0
               (Prims.op_LessThanOrEqual
                (FStar.SizeT.v @x2)
                (FStar.Seq.Base.length
                 U_zero
                 @x0
                 (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
           (or
            label_5
            (BoxBool_proj_0
             (Prims.op_LessThanOrEqual
              (FStar.SizeT.v @x3)
              (FStar.Seq.Base.length
               U_zero
               @x0
               (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
           (or
            label_6
            (BoxBool_proj_0
             (Prims.op_LessThanOrEqual
              (FStar.Seq.Base.length
               U_zero
               @x0
               (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
              (FStar.Seq.Base.length
               U_zero
               @x0
               (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 1)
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

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit) (v': FStar.Seq.Base.seq t)
;   (__: Prims.unit).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v j <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(171,44-171,50): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Slice.Util.fst(172,43-182,3): post_hint_typing
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x9 Prims.unit))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x2)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(171,58-171,63)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x2))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x2)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit) (v': FStar.Seq.Base.seq t)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)).
;   FStar.SizeT.v j <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(174,4-174,8): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(174,4-174,16): st
; @Pulse.Lib.Slice.Util.fst(174,4-174,16): Tm_ST
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(173,4-173,24): check_assert
; @Pulse.Lib.Slice.Util.fst(173,4-173,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(173,4-181,80): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(190,22-190,27)
      (and
       (or
        label_1
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit) (v': FStar.Seq.Base.seq t)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)) (__: Prims.unit).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==>
;   0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(175,4-175,8): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(175,4-175,14): st
; @Pulse.Lib.Slice.Util.fst(175,4-175,14): Tm_ST
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(173,4-173,24): check_assert
; @Pulse.Lib.Slice.Util.fst(173,4-173,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(173,4-181,80): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x12 Prims.unit)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(175,4-175,8)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(175,4-175,8)
        (FStar.SizeT.fits (FStar.SizeT.v @x2))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(189,22-189,27)
      (and
       (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x2))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x2)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 4)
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

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit) (v': FStar.Seq.Base.seq t)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)) (__: Prims.unit) (__: Prims.unit).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v j <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(176,11-181,79): core_check_term
; @Pulse.Lib.Slice.Util.fst(176,4-181,79): check_assert
; @Pulse.Lib.Slice.Util.fst(176,4-181,79): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(173,4-173,24): check_assert
; @Pulse.Lib.Slice.Util.fst(173,4-173,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(173,4-181,80): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(177,40-178,27)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(177,59-177,67)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(177,59-177,67)
         (FStar.SizeT.fits (FStar.SizeT.v @x2)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(177,40-177,54)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x2))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x2)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit) (v': FStar.Seq.Base.seq t)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (FStar.Seq.Base.equal (FStar.Seq.Base.append (FStar.Seq.Base.append (FStar.Seq.Base.slice
;                     v
;                     0
;                     (FStar.SizeT.v i))
;                 v')
;             (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v)))
;         (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i))
;             (FStar.Seq.Base.append v'
;                 (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v)))))).
;   Pulse.Lib.Slice.pts_to s
;     (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i))
;         (FStar.Seq.Base.append v'
;             (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v)))) ==
;   Pulse.Lib.Slice.pts_to s
;     (FStar.Seq.Base.append (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i)) v')
;         (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v)))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType
        @x14
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Seq.Base.slice
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
             (BoxInt 0)
             (FStar.SizeT.v @x2))
            @x8)
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (BoxInt 0)
            (FStar.SizeT.v @x2))
           (FStar.Seq.Base.append
            U_zero
            @x0
            @x8
            (FStar.Seq.Base.slice
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
             (FStar.SizeT.v @x3)
             (FStar.Seq.Base.length
              U_zero
              @x0
              (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))))
      ;; def=Pulse.Lib.Slice.Util.fst(164,35-175,14); use=Pulse.Lib.Slice.Util.fst(164,35-175,14)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(164,35-175,14); use=Pulse.Lib.Slice.Util.fst(164,35-175,14)
       (=
        (Pulse.Lib.Slice.pts_to
         @x0
         @x1
         (BoxReal 1.0)
         (FStar.Seq.Base.append
          U_zero
          @x0
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (BoxInt 0)
           (FStar.SizeT.v @x2))
          (FStar.Seq.Base.append
           U_zero
           @x0
           @x8
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))
        (Pulse.Lib.Slice.pts_to
         @x0
         @x1
         (BoxReal 1.0)
         (FStar.Seq.Base.append
          U_zero
          @x0
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (BoxInt 0)
            (FStar.SizeT.v @x2))
           @x8)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x3)
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit) (v': FStar.Seq.Base.seq t)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)) (__: Prims.unit) (__: Prims.unit).
;   FStar.Seq.Base.equal (FStar.Seq.Base.append (FStar.Seq.Base.append (FStar.Seq.Base.slice v
;                 0
;                 (FStar.SizeT.v i))
;             v')
;         (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v)))
;     (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i))
;         (FStar.Seq.Base.append v'
;             (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v))))
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(176,4-181,79): check_assert
; @Pulse.Lib.Slice.Util.fst(176,4-181,79): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(175,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): check_bind
; @Pulse.Lib.Slice.Util.fst(174,4-181,80): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(173,4-173,24): check_assert
; @Pulse.Lib.Slice.Util.fst(173,4-173,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(173,4-181,80): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit))
      ;; def=Pulse.Lib.Slice.Util.fst(164,35-181,75); use=Pulse.Lib.Slice.Util.fst(164,35-181,75)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(164,35-181,75); use=Pulse.Lib.Slice.Util.fst(164,35-181,75)
       (Valid
        ;; def=Pulse.Lib.Slice.Util.fst(164,35-181,75); use=Pulse.Lib.Slice.Util.fst(164,35-181,75)
        (FStar.Seq.Base.equal
         U_zero
         @x0
         (FStar.Seq.Base.append
          U_zero
          @x0
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (BoxInt 0)
            (FStar.SizeT.v @x2))
           @x8)
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (FStar.SizeT.v @x3)
           (FStar.Seq.Base.length
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))))
         (FStar.Seq.Base.append
          U_zero
          @x0
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
           (BoxInt 0)
           (FStar.SizeT.v @x2))
          (FStar.Seq.Base.append
           U_zero
           @x0
           @x8
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 7)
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

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit) (x: FStar.Seq.Base.seq t)
;   (x: FStar.Seq.Base.seq t) (x: FStar.Seq.Base.seq t) (_: Prims.unit).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v j <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x9 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x10 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x11 Prims.unit))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x2)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(171,58-171,63)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x2))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x2)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Slice.subslice_rest (Term Term Term Term Term Term Term) Term)
(declare-fun Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f (Term Term Term Term Term Term Term Term) Term)
(declare-fun Tm_abs_4971265af4c4a88338e15bf78388ed67 (Term Term Term Term Term Term Term) Term)
(declare-fun
 Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b
 (Term Term Term Term Term Term Term Term Term)
 Term)
; s: slice t -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f (Term) Term)
; interpretation_Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f
;;; Fact-ids: Name Pulse.Lib.Slice.from_array; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(50,128-50,137); use=Pulse.Lib.Slice.fsti(50,124-50,127)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f @x1))
     (and
      ;; def=Pulse.Lib.Slice.fsti(50,128-50,137); use=Pulse.Lib.Slice.fsti(50,124-50,127)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.Slice.slice @x1))
         (HasType (ApplyTT @x0 @x2) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Slice_interpretation_Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f @x1)))
    :qid Pulse.Lib.Slice_interpretation_Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f))
  :named Pulse.Lib.Slice_interpretation_Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f))
; Equation for Pulse.Lib.Slice.subslice_rest
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(185,4-185,17); use=Pulse.Lib.Slice.fsti(185,4-185,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.Lib.Slice.subslice_rest @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Pulse.Lib.Slice.slice @x0)
      (Tm_abs_4971265af4c4a88338e15bf78388ed67 @x0 @x2 @x1 @x3 @x6 @x4 @x5)))
    :pattern ((Pulse.Lib.Slice.subslice_rest @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_Pulse.Lib.Slice.subslice_rest))
  :named defn_equation_Pulse.Lib.Slice.subslice_rest))
; Equation for Pulse.Lib.Slice.subslice_rest
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(185,4-185,17); use=Pulse.Lib.Slice.fsti(185,4-185,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (Pulse.Lib.Slice.subslice_rest @x0 @x1 @x2 @x3 @x4 @x5 @x6))
     ;; def=Pulse.Lib.Slice.fsti(186,2-190,54); use=Pulse.Lib.Slice.fsti(186,2-190,54)
     (Valid
      ;; def=Pulse.Lib.Slice.fsti(186,2-190,54); use=Pulse.Lib.Slice.fsti(186,2-190,54)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       (Pulse.Lib.Slice.slice @x0)
       (Tm_abs_4971265af4c4a88338e15bf78388ed67 @x0 @x2 @x1 @x3 @x6 @x4 @x5))))
    :pattern ((Pulse.Lib.Slice.subslice_rest @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_Pulse.Lib.Slice.subslice_rest))
  :named equation_Pulse.Lib.Slice.subslice_rest))
; interpretation_Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(186,16-190,54); use=Pulse.Lib.Slice.fsti(186,16-190,54)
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
   (! (=
     (ApplyTT (Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x0)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Pulse.Lib.Slice.slice @x1)
      (Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b @x1 @x2 @x3 @x0 @x4 @x5 @x6 @x7 @x8)))
    :pattern
     ((ApplyTT (Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f))
  :named interpretation_Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f))
; interpretation_Tm_abs_4971265af4c4a88338e15bf78388ed67
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(186,13-190,54); use=Pulse.Lib.Slice.fsti(186,13-190,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_4971265af4c4a88338e15bf78388ed67 @x1 @x2 @x3 @x4 @x5 @x6 @x7) @x0)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Pulse.Lib.Slice.slice @x1)
      (Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f @x1 @x2 @x0 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((ApplyTT (Tm_abs_4971265af4c4a88338e15bf78388ed67 @x1 @x2 @x3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_4971265af4c4a88338e15bf78388ed67))
  :named interpretation_Tm_abs_4971265af4c4a88338e15bf78388ed67))
; interpretation_Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(187,4-190,54); use=Pulse.Lib.Slice.fsti(187,4-190,54)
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
   (! (=
     (ApplyTT (Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Slice.is_split @x1 @x2 @x3 @x4)
      (Pulse.Lib.Core.op_Star_Star
       (Pulse.Lib.Slice.is_split @x1 @x4 @x5 @x0)
       (Pulse.Lib.Core.op_Star_Star
        (Pulse.Lib.Slice.pts_to
         @x1
         @x3
         @x6
         (FStar.Seq.Base.slice
          U_zero
          @x1
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x7)
          (BoxInt 0)
          (FStar.SizeT.v @x8)))
        (Pulse.Lib.Slice.pts_to
         @x1
         @x0
         @x6
         (FStar.Seq.Base.slice
          U_zero
          @x1
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x7)
          (FStar.SizeT.v @x9)
          (FStar.Seq.Base.length
           U_zero
           @x1
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x7))))))))
    :pattern
     ((ApplyTT (Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9) @x0))
    :qid interpretation_Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b))
  :named interpretation_Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b))
; kinding_Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f
;;; Fact-ids: Name Pulse.Lib.Slice.from_array; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(50,128-50,137); use=Pulse.Lib.Slice.fsti(50,124-50,127)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f))
  :named kinding_Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f))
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
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(185,4-185,17); use=Pulse.Lib.Slice.fsti(185,4-185,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.Lib.Slice.slice @x0))
      (HasType @x2 (Pulse.Lib.Slice.slice @x0))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 (FStar.SizeT.t Dummy_value))
      (HasType @x5 (FStar.SizeT.t Dummy_value))
      (HasType @x6 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x4 @x5 @x0)))
     (HasType (Pulse.Lib.Slice.subslice_rest @x0 @x1 @x2 @x3 @x4 @x5 @x6) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Slice.subslice_rest @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.Lib.Slice.subslice_rest))
  :named typing_Pulse.Lib.Slice.subslice_rest))
; typing_Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(186,16-190,54); use=Pulse.Lib.Slice.fsti(186,16-190,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f @x0))
    :pattern ((Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f))
  :named typing_Tm_abs_2f8a42b4d2fc401afa1b98ce4f66323f))
; typing_Tm_abs_4971265af4c4a88338e15bf78388ed67
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(186,13-190,54); use=Pulse.Lib.Slice.fsti(186,13-190,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_4971265af4c4a88338e15bf78388ed67 @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f @x0))
    :pattern ((Tm_abs_4971265af4c4a88338e15bf78388ed67 @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_4971265af4c4a88338e15bf78388ed67))
  :named typing_Tm_abs_4971265af4c4a88338e15bf78388ed67))
; typing_Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b
;;; Fact-ids: Name Pulse.Lib.Slice.subslice_rest; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(187,4-190,54); use=Pulse.Lib.Slice.fsti(187,4-190,54)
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
   (! (HasType
     (Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_arrow_7b4fa2f5a2f71b9e8cfaac96b30a799f @x0))
    :pattern ((Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b))
  :named typing_Tm_abs_f5b1ec71246e85aafd117eaf851d7b4b))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_09909dcea142e87229206abb56f1b322 (Term Term Term Term Term Term) Term)
; typing_Tm_abs_09909dcea142e87229206abb56f1b322
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(171,44-171,50); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_09909dcea142e87229206abb56f1b322 @x0 @x1 @x2 @x3 @x4 @x5)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_09909dcea142e87229206abb56f1b322 @x0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_09909dcea142e87229206abb56f1b322))
  :named typing_Tm_abs_09909dcea142e87229206abb56f1b322))
; interpretation_Tm_abs_09909dcea142e87229206abb56f1b322
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(171,44-171,50); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_09909dcea142e87229206abb56f1b322 @x1 @x2 @x3 @x4 @x5 @x6) @x0)
     (Pulse.Lib.Slice.pts_to
      @x1
      @x2
      (BoxReal 1.0)
      (FStar.Seq.Base.append
       U_zero
       @x1
       (FStar.Seq.Base.append
        U_zero
        @x1
        (FStar.Seq.Base.slice
         U_zero
         @x1
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x3)
         (BoxInt 0)
         (FStar.SizeT.v @x4))
        @x5)
       (FStar.Seq.Base.slice
        U_zero
        @x1
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x3)
        (FStar.SizeT.v @x6)
        (FStar.Seq.Base.length
         U_zero
         @x1
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x3))))))
    :pattern ((ApplyTT (Tm_abs_09909dcea142e87229206abb56f1b322 @x1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_09909dcea142e87229206abb56f1b322))
  :named interpretation_Tm_abs_09909dcea142e87229206abb56f1b322))
; x: Seq.Base.seq t   -> ghost fn        requires S.subslice_rest res s 1.0R i j v ** S.pts_to res x        ensures          S.pts_to s            (Seq.Base.append (Seq.Base.append (Seq.Base.slice v 0 (SZ.v i)) x)                (Seq.Base.slice v (SZ.v j) (Seq.Base.length v)))
(declare-fun Tm_arrow_80405ea11a663076d697a407c9a4d2bd (Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_80405ea11a663076d697a407c9a4d2bd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(32,7-32,16); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_80405ea11a663076d697a407c9a4d2bd @x0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_80405ea11a663076d697a407c9a4d2bd @x0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_80405ea11a663076d697a407c9a4d2bd))
  :named kinding_Tm_arrow_80405ea11a663076d697a407c9a4d2bd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(32,7-32,16); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_80405ea11a663076d697a407c9a4d2bd @x2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_80405ea11a663076d697a407c9a4d2bd @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_80405ea11a663076d697a407c9a4d2bd))
  :named Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_80405ea11a663076d697a407c9a4d2bd))
; interpretation_Tm_arrow_80405ea11a663076d697a407c9a4d2bd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(32,7-32,16); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_80405ea11a663076d697a407c9a4d2bd @x1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Lib.Slice.fsti(32,7-32,16); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (FStar.Seq.Base.seq U_zero @x1))
         (HasType
          (ApplyTT @x0 @x7)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Slice.subslice_rest @x1 @x2 @x3 (BoxReal 1.0) @x4 @x5 @x6)
            (Pulse.Lib.Slice.pts_to @x1 @x2 (BoxReal 1.0) @x7))
           (Tm_abs_09909dcea142e87229206abb56f1b322 @x1 @x3 @x6 @x4 @x7 @x5))))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_80405ea11a663076d697a407c9a4d2bd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_80405ea11a663076d697a407c9a4d2bd @x1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_80405ea11a663076d697a407c9a4d2bd))
  :named Pulse.Lib.Slice.Util_interpretation_Tm_arrow_80405ea11a663076d697a407c9a4d2bd))
; _: unit -> x: Seq.Base.seq t   -> ghost fn        requires S.subslice_rest res s 1.0R i j v ** S.pts_to res x        ensures          S.pts_to s            (Seq.Base.append (Seq.Base.append (Seq.Base.slice v 0 (SZ.v i)) x)                (Seq.Base.slice v (SZ.v j) (Seq.Base.length v)))
(declare-fun Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf (Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(35,47-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf @x0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf @x0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf))
  :named kinding_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(35,47-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf @x2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf))
  :named Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf))
; interpretation_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(35,47-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf @x1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=Pulse.Class.Introducable.fst(35,47-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_arrow_80405ea11a663076d697a407c9a4d2bd @x1 @x2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf @x1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf))
  :named Pulse.Lib.Slice.Util_interpretation_Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf))
; __: unit -> _: unit -> x: Seq.Base.seq t   -> ghost fn        requires S.subslice_rest res s 1.0R i j v ** S.pts_to res x        ensures          S.pts_to s            (Seq.Base.append (Seq.Base.append (Seq.Base.slice v 0 (SZ.v i)) x)                (Seq.Base.slice v (SZ.v j) (Seq.Base.length v)))
(declare-fun Tm_arrow_3e5a50fde31a2c41816403ea102076fc (Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_3e5a50fde31a2c41816403ea102076fc
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_3e5a50fde31a2c41816403ea102076fc @x0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_3e5a50fde31a2c41816403ea102076fc @x0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_3e5a50fde31a2c41816403ea102076fc))
  :named kinding_Tm_arrow_3e5a50fde31a2c41816403ea102076fc))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3e5a50fde31a2c41816403ea102076fc @x2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_3e5a50fde31a2c41816403ea102076fc @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_3e5a50fde31a2c41816403ea102076fc))
  :named Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_3e5a50fde31a2c41816403ea102076fc))
; interpretation_Tm_arrow_3e5a50fde31a2c41816403ea102076fc
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3e5a50fde31a2c41816403ea102076fc @x1 @x2 @x3 @x4 @x5 @x6))
     (and
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 Prims.unit)
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_arrow_ffaa5f8cd2308c600994bb51f594b1bf @x1 @x2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x7))
        :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_3e5a50fde31a2c41816403ea102076fc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3e5a50fde31a2c41816403ea102076fc @x1 @x2 @x3 @x4 @x5 @x6)))
    :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_3e5a50fde31a2c41816403ea102076fc))
  :named Pulse.Lib.Slice.Util_interpretation_Tm_arrow_3e5a50fde31a2c41816403ea102076fc))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (i: FStar.SizeT.t)
;   (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t)
;   (k:
;   (__: Prims.unit -> _: Prims.unit -> x: FStar.Seq.Base.seq t
;       -> ghost fn
;            requires Pulse.Lib.Slice.subslice_rest res s 1.0R i j v ** Pulse.Lib.Slice.pts_to res x
;            ensures
;              Pulse.Lib.Slice.pts_to s
;                (FStar.Seq.Base.append (FStar.Seq.Base.append (FStar.Seq.Base.slice v
;                            0
;                            (FStar.SizeT.v i))
;                        x)
;                    (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v)))))
;   (v': FStar.Seq.Base.seq t).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v j <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): st
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): Tm_ST
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-182,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(171,2-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(169,1-184,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade_mut] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x2 @x3 @x0))
       (HasType @x5 (Pulse.Lib.Slice.slice @x0))
       (HasType @x6 (Tm_arrow_3e5a50fde31a2c41816403ea102076fc @x0 @x5 @x1 @x2 @x3 @x4))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0)))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(171,58-171,115)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(171,72-171,73)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(171,72-171,73)
         (FStar.SizeT.fits (FStar.SizeT.v @x2)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(171,58-171,63)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x2))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x2)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade_mut, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (__: Pulse.Lib.Slice.slice t).
;   FStar.SizeT.fits (FStar.SizeT.v j) ==>
;   FStar.SizeT.v i <= FStar.SizeT.v j && FStar.SizeT.v j <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(192,10-193,9): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(192,47-192,51)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(192,47-192,51)
        (FStar.SizeT.fits (FStar.SizeT.v @x4))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(192,29-192,34)
      (and
       (or
        label_1
        (BoxBool_proj_0 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.SizeT.v @x4))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x4)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t)
;   (__: Prims.unit)
;   (_: Prims.unit).
;   FStar.SizeT.fits (FStar.SizeT.v j) ==>
;   FStar.SizeT.v i <= FStar.SizeT.v j && FStar.SizeT.v j <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Trade.fsti(64,47-64,61): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
        (FStar.SizeT.fits (FStar.SizeT.v @x4))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(197,26-197,31)
      (and
       (or
        label_1
        (BoxBool_proj_0 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.SizeT.v @x4))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x4)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 2)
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

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)).
;   (FStar.SizeT.fits (FStar.SizeT.v j) ==>
;     FStar.SizeT.v i <= FStar.SizeT.v j && FStar.SizeT.v j <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v j <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(201,4-201,8): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(201,4-201,16): st
; @Pulse.Lib.Slice.Util.fst(201,4-201,16): Tm_ST
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(200,4-200,24): check_assert
; @Pulse.Lib.Slice.Util.fst(200,4-200,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(200,4-204,90): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(190,22-190,27)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(201,4-201,8)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(201,4-201,8)
         (FStar.SizeT.fits (FStar.SizeT.v @x4)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(197,26-197,31)
        (and
         (or
          label_1
          (BoxBool_proj_0 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.SizeT.v @x4))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x4)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x4)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)) (__: Prims.unit).
;   FStar.SizeT.fits (FStar.SizeT.v i) ==>
;   0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(202,4-202,8): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(202,4-202,14): st
; @Pulse.Lib.Slice.Util.fst(202,4-202,14): Tm_ST
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(200,4-200,24): check_assert
; @Pulse.Lib.Slice.Util.fst(200,4-200,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(200,4-204,90): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x12 Prims.unit)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(202,4-202,8)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(202,4-202,8)
        (FStar.SizeT.fits (FStar.SizeT.v @x3))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.fsti(189,22-189,27)
      (and
       (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x3)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 4)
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

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)) (__: Prims.unit) (__: Prims.unit).
;   (FStar.SizeT.fits (FStar.SizeT.v i) ==>
;     0 <= FStar.SizeT.v i && FStar.SizeT.v i <= FStar.Seq.Base.length v) /\
;   FStar.SizeT.v j <= FStar.Seq.Base.length v && FStar.Seq.Base.length v <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(203,11-204,89): core_check_term
; @Pulse.Lib.Slice.Util.fst(203,4-204,89): check_assert
; @Pulse.Lib.Slice.Util.fst(203,4-204,89): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(200,4-200,24): check_assert
; @Pulse.Lib.Slice.Util.fst(200,4-200,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(200,4-204,90): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(203,43-204,60)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(203,57-203,65)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(203,57-203,65)
         (FStar.SizeT.fits (FStar.SizeT.v @x3)))
        ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(203,43-203,52)
        (and
         (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x3))))
         (or
          label_2
          (BoxBool_proj_0
           (Prims.op_LessThanOrEqual
            (FStar.SizeT.v @x3)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
       (or
        label_3
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x4)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))
       (or
        label_4
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (FStar.Seq.Base.equal v
;         (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i))
;             (FStar.Seq.Base.append (FStar.Seq.Base.slice v (FStar.SizeT.v i) (FStar.SizeT.v j))
;                 (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v)))))).
;   Pulse.Lib.Slice.pts_to s
;     (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i))
;         (FStar.Seq.Base.append (FStar.Seq.Base.slice v (FStar.SizeT.v i) (FStar.SizeT.v j))
;             (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v)))) ==
;   Pulse.Lib.Slice.pts_to s v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType
        @x14
        (Prims.squash
         (FStar.Seq.Base.equal
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
            (BoxInt 0)
            (FStar.SizeT.v @x3))
           (FStar.Seq.Base.append
            U_zero
            @x0
            (FStar.Seq.Base.slice
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
             (FStar.SizeT.v @x3)
             (FStar.SizeT.v @x4))
            (FStar.Seq.Base.slice
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
             (FStar.SizeT.v @x4)
             (FStar.Seq.Base.length
              U_zero
              @x0
              (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))))
      ;; def=Pulse.Lib.Slice.Util.fst(189,31-202,14); use=Pulse.Lib.Slice.Util.fst(189,31-202,14)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(189,31-202,14); use=Pulse.Lib.Slice.Util.fst(189,31-202,14)
       (=
        (Pulse.Lib.Slice.pts_to
         @x0
         @x1
         @x2
         (FStar.Seq.Base.append
          U_zero
          @x0
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
           (BoxInt 0)
           (FStar.SizeT.v @x3))
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
            (FStar.SizeT.v @x3)
            (FStar.SizeT.v @x4))
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
            (FStar.SizeT.v @x4)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5))))))
        (Pulse.Lib.Slice.pts_to
         @x0
         @x1
         @x2
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0) (s: Pulse.Lib.Slice.slice t) (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t) (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t) (__: Prims.unit) (_: Prims.unit)
;   (_s19: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s210: FStar.Ghost.erased (Pulse.Lib.Slice.slice t))
;   (_s311: FStar.Ghost.erased (Pulse.Lib.Slice.slice t)) (__: Prims.unit) (__: Prims.unit).
;   FStar.Seq.Base.equal v
;     (FStar.Seq.Base.append (FStar.Seq.Base.slice v 0 (FStar.SizeT.v i))
;         (FStar.Seq.Base.append (FStar.Seq.Base.slice v (FStar.SizeT.v i) (FStar.SizeT.v j))
;             (FStar.Seq.Base.slice v (FStar.SizeT.v j) (FStar.Seq.Base.length v))))
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(203,4-204,89): check_assert
; @Pulse.Lib.Slice.Util.fst(203,4-204,89): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(202,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): check_bind
; @Pulse.Lib.Slice.Util.fst(201,4-204,90): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(200,4-200,24): check_assert
; @Pulse.Lib.Slice.Util.fst(200,4-200,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Slice.Util.fst(200,4-204,90): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       (HasType @x9 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.Lib.Slice.slice @x0)))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit))
      ;; def=Pulse.Lib.Slice.Util.fst(189,70-204,85); use=Pulse.Lib.Slice.Util.fst(189,66-204,85)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(189,70-204,85); use=Pulse.Lib.Slice.Util.fst(189,66-204,85)
       (Valid
        ;; def=Pulse.Lib.Slice.Util.fst(189,70-204,85); use=Pulse.Lib.Slice.Util.fst(189,66-204,85)
        (FStar.Seq.Base.equal
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
         (FStar.Seq.Base.append
          U_zero
          @x0
          (FStar.Seq.Base.slice
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
           (BoxInt 0)
           (FStar.SizeT.v @x3))
          (FStar.Seq.Base.append
           U_zero
           @x0
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
            (FStar.SizeT.v @x3)
            (FStar.SizeT.v @x4))
           (FStar.Seq.Base.slice
            U_zero
            @x0
            (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)
            (FStar.SizeT.v @x4)
            (FStar.Seq.Base.length
             U_zero
             @x0
             (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t)
;   (__: Prims.unit)
;   (_: Prims.unit).
;   FStar.SizeT.fits (FStar.SizeT.v j) ==>
;   FStar.SizeT.v i <= FStar.SizeT.v j && FStar.SizeT.v j <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
        (FStar.SizeT.fits (FStar.SizeT.v @x4))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(197,26-197,31)
      (and
       (or
        label_1
        (BoxBool_proj_0 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.SizeT.v @x4))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x4)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_7adc7002d05825a7056bfc33aff82401 (Term Term Term Term) Term)
; typing_Tm_abs_7adc7002d05825a7056bfc33aff82401
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(197,58-197,64); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7adc7002d05825a7056bfc33aff82401 @x0 @x1 @x2 @x3)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_7adc7002d05825a7056bfc33aff82401 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_7adc7002d05825a7056bfc33aff82401))
  :named typing_Tm_abs_7adc7002d05825a7056bfc33aff82401))
; interpretation_Tm_abs_7adc7002d05825a7056bfc33aff82401
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(197,58-197,64); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_7adc7002d05825a7056bfc33aff82401 @x1 @x2 @x3 @x4) @x0)
     (Pulse.Lib.Slice.pts_to
      @x1
      @x2
      @x3
      (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x4)))
    :pattern ((ApplyTT (Tm_abs_7adc7002d05825a7056bfc33aff82401 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_7adc7002d05825a7056bfc33aff82401))
  :named interpretation_Tm_abs_7adc7002d05825a7056bfc33aff82401))
; _: unit   -> ghost fn        requires S.subslice_rest res s p i j v ** S.pts_to res (Seq.Base.slice v (SZ.v i) (SZ.v j))        ensures S.pts_to s v
(declare-fun Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc (Term Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(28,33-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc @x0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc))
  :named kinding_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(28,33-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc))
  :named Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc))
; interpretation_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Class.Introducable.fst(28,33-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=Pulse.Class.Introducable.fst(28,33-35,51); use=Pulse.Lib.Pervasives.fst(31,35-31,40)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 Prims.unit)
         (HasType
          (ApplyTT @x0 @x8)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Slice.subslice_rest @x1 @x2 @x3 @x4 @x5 @x6 @x7)
            (Pulse.Lib.Slice.pts_to
             @x1
             @x2
             @x4
             (FStar.Seq.Base.slice
              U_zero
              @x1
              (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x1) @x7)
              (FStar.SizeT.v @x5)
              (FStar.SizeT.v @x6))))
           (Tm_abs_7adc7002d05825a7056bfc33aff82401 @x1 @x3 @x4 @x7))))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc))
  :named Pulse.Lib.Slice.Util_interpretation_Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc))
; __: unit -> _: unit   -> ghost fn        requires S.subslice_rest res s p i j v ** S.pts_to res (Seq.Base.slice v (SZ.v i) (SZ.v j))        ensures S.pts_to s v
(declare-fun Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8 (Term Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8 @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8 @x0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8))
  :named kinding_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8))
  :named Pulse.Lib.Slice.Util_pre_typing_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8))
; interpretation_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8
;;; Fact-ids: 
(assert
 (! (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 Prims.unit)
         (HasType
          (ApplyTT @x0 @x8)
          (Tm_arrow_b5ef5b6882941f0899d59e6f70c908fc @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.Slice.Util_interpretation_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8))
  :named Pulse.Lib.Slice.Util_interpretation_Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (i: FStar.SizeT.t)
;   (j: FStar.SizeT.t)
;   (v:
;   FStar.Ghost.erased (FStar.Seq.Base.seq t)
;     {FStar.SizeT.v i <= FStar.SizeT.v j /\ FStar.SizeT.v j <= FStar.Seq.Base.length v})
;   (res: Pulse.Lib.Slice.slice t)
;   (k:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires
;              Pulse.Lib.Slice.subslice_rest res s p i j v **
;              Pulse.Lib.Slice.pts_to res (FStar.Seq.Base.slice v (FStar.SizeT.v i) (FStar.SizeT.v j))
;            ensures Pulse.Lib.Slice.pts_to s v)).
;   FStar.SizeT.fits (FStar.SizeT.v j) ==>
;   FStar.SizeT.v i <= FStar.SizeT.v j && FStar.SizeT.v j <= FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): core_check_term_at_type
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): st
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): Tm_ST
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-205,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(196,2-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(194,1-206,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.subslice_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.SizeT.t Dummy_value))
       (HasType @x5 (Tm_refine_f8cdc94c8e43423d12cb19004391c3de @x3 @x4 @x0))
       (HasType @x6 (Pulse.Lib.Slice.slice @x0))
       (HasType @x7 (Tm_arrow_8d1ea079ae532a55833a1a1019fa50d8 @x0 @x6 @x1 @x2 @x3 @x4 @x5))
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(197,44-197,48)
       (Valid
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Slice.Util.fst(197,44-197,48)
        (FStar.SizeT.fits (FStar.SizeT.v @x4))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Slice.Util.fst(197,26-197,31)
      (and
       (or
        label_1
        (BoxBool_proj_0 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x3) (FStar.SizeT.v @x4))))
       (or
        label_2
        (BoxBool_proj_0
         (Prims.op_LessThanOrEqual
          (FStar.SizeT.v @x4)
          (FStar.Seq.Base.length
           U_zero
           @x0
           (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x5)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.subslice_trade, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.ArrayPtr.ptr (Term) Term)
; free var typing
;;; Fact-ids: Name Pulse.Lib.ArrayPtr.ptr; Namespace Pulse.Lib.ArrayPtr
(assert
 (! ;; def=Pulse.Lib.ArrayPtr.fsti(36,4-36,7); use=Pulse.Lib.ArrayPtr.fsti(36,4-36,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.Lib.ArrayPtr.ptr @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.ArrayPtr.ptr @x0))
    :qid typing_Pulse.Lib.ArrayPtr.ptr))
  :named typing_Pulse.Lib.ArrayPtr.ptr))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fc704a0805fd56c83362b869aaab9446 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(215,78-217,56); use=Pulse.Lib.Slice.Util.fst(215,74-217,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fc704a0805fd56c83362b869aaab9446 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fc704a0805fd56c83362b869aaab9446 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fc704a0805fd56c83362b869aaab9446))
  :named refinement_kinding_Tm_refine_fc704a0805fd56c83362b869aaab9446))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(215,78-217,56); use=Pulse.Lib.Slice.Util.fst(215,74-217,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc704a0805fd56c83362b869aaab9446 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(215,78-217,56); use=Pulse.Lib.Slice.Util.fst(215,74-217,56)
      (=
       (FStar.SizeT.v @x2)
       (FStar.Seq.Base.length
        U_zero
        @x3
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x3) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc704a0805fd56c83362b869aaab9446 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_fc704a0805fd56c83362b869aaab9446))
  :named refinement_interpretation_Tm_refine_fc704a0805fd56c83362b869aaab9446))
; haseq for Tm_refine_fc704a0805fd56c83362b869aaab9446
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(215,78-217,56); use=Pulse.Lib.Slice.Util.fst(215,74-217,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fc704a0805fd56c83362b869aaab9446 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fc704a0805fd56c83362b869aaab9446 @x0 @x1 @x2))))
    :qid haseqTm_refine_fc704a0805fd56c83362b869aaab9446))
  :named haseqTm_refine_fc704a0805fd56c83362b869aaab9446))
; Encoding query formula : forall (t: Type0)
;   (a: Pulse.Lib.ArrayPtr.ptr t)
;   (p: PulseCore.FractionalPermission.perm)
;   (alen: FStar.SizeT.t)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__: Prims.squash (FStar.SizeT.v alen == FStar.Seq.Base.length v)).
;   FStar.SizeT.v alen == FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(226,10-226,40): st
; @Pulse.Lib.Slice.Util.fst(226,10-226,40): Tm_ST
; @Pulse.Lib.Slice.Util.fst(225,1-231,3): check_bind
; @Pulse.Lib.Slice.Util.fst(225,1-231,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(225,1-231,3): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(225,1-231,3): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(225,1-231,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.arrayptr_to_slice_intro_trade] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.ArrayPtr.ptr @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x5 (Tm_refine_fc704a0805fd56c83362b869aaab9446 @x3 @x0 @x4)))
      ;; def=Pulse.Lib.Slice.Util.fst(215,24-226,40); use=Pulse.Lib.Slice.Util.fst(215,24-226,40)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(215,24-226,40); use=Pulse.Lib.Slice.Util.fst(215,24-226,40)
       (=
        (FStar.SizeT.v @x3)
        (FStar.Seq.Base.length
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x4)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.arrayptr_to_slice_intro_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Slice.len (Term Term) Term)
; free var typing
;;; Fact-ids: Name Pulse.Lib.Slice.len; Namespace Pulse.Lib.Slice
(assert
 (! ;; def=Pulse.Lib.Slice.fsti(26,4-26,7); use=Pulse.Lib.Slice.fsti(26,4-26,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Slice.slice @x0)))
     (HasType (Pulse.Lib.Slice.len @x0 @x1) (FStar.SizeT.t Dummy_value)))
    :pattern ((Pulse.Lib.Slice.len @x0 @x1))
    :qid typing_Pulse.Lib.Slice.len))
  :named typing_Pulse.Lib.Slice.len))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fbf862e8c79c4159d06753f74e87af36 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(236,23-247,14); use=Pulse.Lib.Slice.Util.fst(236,23-247,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fbf862e8c79c4159d06753f74e87af36 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fbf862e8c79c4159d06753f74e87af36 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fbf862e8c79c4159d06753f74e87af36))
  :named refinement_kinding_Tm_refine_fbf862e8c79c4159d06753f74e87af36))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(236,23-247,14); use=Pulse.Lib.Slice.Util.fst(236,23-247,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fbf862e8c79c4159d06753f74e87af36 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Slice.Util.fst(236,23-247,14); use=Pulse.Lib.Slice.Util.fst(236,23-247,14)
      (=
       (FStar.Seq.Base.length
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x2) @x3))
       (FStar.SizeT.v (Pulse.Lib.Slice.len @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fbf862e8c79c4159d06753f74e87af36 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_fbf862e8c79c4159d06753f74e87af36))
  :named refinement_interpretation_Tm_refine_fbf862e8c79c4159d06753f74e87af36))
; haseq for Tm_refine_fbf862e8c79c4159d06753f74e87af36
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Slice.Util.fst(236,23-247,14); use=Pulse.Lib.Slice.Util.fst(236,23-247,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fbf862e8c79c4159d06753f74e87af36 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fbf862e8c79c4159d06753f74e87af36 @x0 @x1 @x2))))
    :qid haseqTm_refine_fbf862e8c79c4159d06753f74e87af36))
  :named haseqTm_refine_fbf862e8c79c4159d06753f74e87af36))
; Encoding query formula : forall (t: Type0)
;   (s: Pulse.Lib.Slice.slice t)
;   (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__: Prims.unit)
;   (__: Prims.squash (FStar.Seq.Base.length v == FStar.SizeT.v (Pulse.Lib.Slice.len s)))
;   (a: Pulse.Lib.ArrayPtr.ptr t)
;   (__: Prims.unit)
;   (_: Prims.unit).
;   FStar.Seq.Base.length v == FStar.SizeT.v (Pulse.Lib.Slice.len s)
; Context: While encoding a query
; @Pulse.Lib.Slice.Util.fst(251,4-251,28): st
; @Pulse.Lib.Slice.Util.fst(251,4-251,28): Tm_ST
; @Pulse.Lib.Slice.Util.fst(251,4-251,28): Tm_Return
; @Pulse.Lib.Slice.Util.fst(251,4-251,28): Tm_ForwardJumpLabel
; @Pulse.Lib.Slice.Util.fst(249,2-252,3): check_bind
; @Pulse.Lib.Slice.Util.fst(249,2-252,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(249,2-253,3): check_bind
; @Pulse.Lib.Slice.Util.fst(249,2-253,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(247,15-253,3): check_bind
; @Pulse.Lib.Slice.Util.fst(247,15-253,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(247,15-253,3): check_tot_bind
; @Pulse.Lib.Slice.Util.fst(247,15-253,3): Tm_TotBind
; @Pulse.Lib.Slice.Util.fst(247,2-253,3): check_bind
; @Pulse.Lib.Slice.Util.fst(247,2-253,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(247,2-253,3): check_bind
; @Pulse.Lib.Slice.Util.fst(247,2-253,3): Tm_Bind
; @Pulse.Lib.Slice.Util.fst(247,2-253,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Slice.Util.slice_to_arrayptr_intro_trade] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Slice.slice @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased U_zero (FStar.Seq.Base.seq U_zero @x0)))
       (HasType @x4 Prims.unit)
       (HasType @x5 (Tm_refine_fbf862e8c79c4159d06753f74e87af36 @x0 @x3 @x1))
       (HasType @x6 (Pulse.Lib.ArrayPtr.ptr @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.Slice.Util.fst(236,23-251,28); use=Pulse.Lib.Slice.Util.fst(236,23-251,26)
      (or
       label_1
       ;; def=Pulse.Lib.Slice.Util.fst(236,23-251,28); use=Pulse.Lib.Slice.Util.fst(236,23-251,26)
       (=
        (FStar.Seq.Base.length
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (FStar.Seq.Base.seq U_zero @x0) @x3))
        (FStar.SizeT.v (Pulse.Lib.Slice.len @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Slice.Util.slice_to_arrayptr_intro_trade, 1)
; STATUS: unsat
