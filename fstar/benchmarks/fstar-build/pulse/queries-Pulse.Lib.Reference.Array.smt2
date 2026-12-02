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
; Constructor
(declare-fun FStar.Pervasives.Native.None (Universe Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.None_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.None_@a (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.Some (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.cons (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.SizeT.fits (Term) Term)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Array.Core.array (Universe Term) Term)
(declare-fun Pulse.Lib.Array.Core.length (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Reference.ref (Universe Term) Term)
(declare-fun Pulse.Lib.Reference.to_array_ghost (Universe Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 108)
  (=
   __@x0
   (FStar.Pervasives.Native.None
    (FStar.Pervasives.Native.None_@0 __@x0)
    (FStar.Pervasives.Native.None_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Some ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (FStar.Pervasives.Native.Some
    (FStar.Pervasives.Native.Some_@0 __@x0)
    (FStar.Pervasives.Native.Some_@a __@x0)
    (FStar.Pervasives.Native.Some_@v __@x0)))))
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
; Assumption: FStar.Pervasives.Native.option__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.option__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      :qid assumption_FStar.Pervasives.Native.option__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.option__uu___haseq))
  :named assumption_FStar.Pervasives.Native.option__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 108 (Term_constr_id (FStar.Pervasives.Native.None @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.None))
  :named constructor_distinct_FStar.Pervasives.Native.None))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 113 (Term_constr_id (FStar.Pervasives.Native.Some @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.Native.Some))
  :named constructor_distinct_FStar.Pervasives.Native.Some))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.option))
  :named constructor_distinct_FStar.Pervasives.Native.option))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x3)))
    :qid data_elim_FStar.Pervasives.Native.None))
  :named data_elim_FStar.Pervasives.Native.None))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid data_elim_FStar.Pervasives.Native.Some))
  :named data_elim_FStar.Pervasives.Native.Some))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.None@tok))
  :named data_typing_intro_FStar.Pervasives.Native.None@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.Some@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Some@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.None @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.None))
  :named disc_equation_FStar.Pervasives.Native.None))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.Some @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.Some))
  :named disc_equation_FStar.Pervasives.Native.Some))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Seq.Base.cons
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Base.cons @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x2) @x3))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Base.cons))
  :named equation_FStar.Seq.Base.cons))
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
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3))
     (or
      (and
       (is-FStar.Pervasives.Native.None @x1)
       (= @u2 (FStar.Pervasives.Native.None_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.None_@a @x1)))
      (and
       (is-FStar.Pervasives.Native.Some @x1)
       (= @u2 (FStar.Pervasives.Native.Some_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.Some_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.option))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.option))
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
; haseq for Tm_refine_c1424615841f28cac7fc34e92b7ff33c
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))))
    :qid haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.option@tok @u0))
     :pattern ((FStar.Pervasives.Native.option@tok @u0))
     :qid kinding_FStar.Pervasives.Native.option@tok))
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Pervasives.Native.option @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Pervasives.Native.option @u0 @x1))
     :qid kinding_FStar.Pervasives.Native.option@tok.1)))
  :named kinding_FStar.Pervasives.Native.option@tok))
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
; Lemma: FStar.Pervasives.invertOption
;;; Fact-ids: Name FStar.Pervasives.invertOption; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=FStar.Pervasives.fsti(581,37-581,79); use=FStar.Pervasives.fsti(581,37-581,79)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1))
        ;; def=FStar.Pervasives.fsti(581,60-581,78); use=FStar.Pervasives.fsti(581,60-581,78)
        (or
         ;; def=FStar.Pervasives.fsti(581,60-581,67); use=FStar.Pervasives.fsti(581,60-581,67)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
         ;; def=FStar.Pervasives.fsti(581,71-581,78); use=FStar.Pervasives.fsti(581,71-581,78)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))))
       :qid lemma_FStar.Pervasives.invertOption.1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid lemma_FStar.Pervasives.invertOption))
  :named lemma_FStar.Pervasives.invertOption))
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
; Lemma: FStar.Seq.Base.lemma_create_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_create_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     ;; def=FStar.Seq.Base.fsti(94,11-94,36); use=FStar.Seq.Base.fsti(94,11-94,36)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_create_len))
  :named lemma_FStar.Seq.Base.lemma_create_len))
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
; Lemma: FStar.Seq.Base.lemma_index_create
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_create; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
     ;; def=FStar.Seq.Base.fsti(135,11-135,38); use=FStar.Seq.Base.fsti(135,11-135,38)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4) @x3))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_create))
  :named lemma_FStar.Seq.Base.lemma_index_create))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@0 (FStar.Pervasives.Native.None @u0 @x1)) @u0)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@0))
  :named projection_inverse_FStar.Pervasives.Native.None_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@a (FStar.Pervasives.Native.None @u0 @x1)) @x1)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@a))
  :named projection_inverse_FStar.Pervasives.Native.None_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@0 (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@0))
  :named projection_inverse_FStar.Pervasives.Native.Some_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@a (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@a))
  :named projection_inverse_FStar.Pervasives.Native.Some_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@v))
  :named projection_inverse_FStar.Pervasives.Native.Some_@v))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(36,48-36,55); use=FStar.Seq.Base.fsti(36,48-36,55)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
    :qid refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Pervasives.Native.Some @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.Native.Some))
  :named subterm_ordering_FStar.Pervasives.Native.Some))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1)
     (FStar.Pervasives.Native.option @u0 @x1))
    :pattern ((ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid token_correspondence_FStar.Pervasives.Native.option@tok))
  :named token_correspondence_FStar.Pervasives.Native.option@tok))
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
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_None))
  :named typing_FStar.Pervasives.Native.uu___is_None))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_Some))
  :named typing_FStar.Pervasives.Native.uu___is_Some))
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
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.cons @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.cons))
  :named typing_FStar.Seq.Base.cons))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.create; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(34,4-34,10); use=FStar.Seq.Base.fsti(34,4-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     (HasType (FStar.Seq.Base.create @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.create @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.create))
  :named typing_FStar.Seq.Base.create))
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
;;; Fact-ids: Name Pulse.Lib.Array.Core.array; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(33,4-33,9); use=Pulse.Lib.Array.Core.fsti(33,4-33,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.Array.Core.array @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Array.Core.array @u0 @x1))
    :qid typing_Pulse.Lib.Array.Core.array))
  :named typing_Pulse.Lib.Array.Core.array))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Array.Core.length; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(35,4-35,10); use=Pulse.Lib.Array.Core.fsti(35,4-35,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1)))
     (HasType (Pulse.Lib.Array.Core.length @u0 @x1 @x2) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((Pulse.Lib.Array.Core.length @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Array.Core.length))
  :named typing_Pulse.Lib.Array.Core.length))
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
;;; Fact-ids: Name Pulse.Lib.Reference.ref; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(28,4-28,7); use=Pulse.Lib.Reference.fsti(28,4-28,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.Reference.ref @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Reference.ref @u0 @x1))
    :qid typing_Pulse.Lib.Reference.ref))
  :named typing_Pulse.Lib.Reference.ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Reference.to_array_ghost; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(158,4-158,18); use=Pulse.Lib.Reference.fsti(158,4-158,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1)))
     (HasType (Pulse.Lib.Reference.to_array_ghost @u0 @x1 @x2) (Pulse.Lib.Array.Core.array @u0 @x1)))
    :pattern ((Pulse.Lib.Reference.to_array_ghost @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Reference.to_array_ghost))
  :named typing_Pulse.Lib.Reference.to_array_ghost))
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
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; haseq for Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2))))
    :qid haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.Reference.ref a)
;   (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased a)
;   (arr: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p arr (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length arr == 1))
;   (i: Prims.nat).
;   i < FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v] ==>
;   Some? (FStar.Seq.Base.index seq![FStar.Pervasives.Native.Some v] i)
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fst(35,2-35,15): st
; @Pulse.Lib.Reference.Array.fst(35,2-35,15): Tm_ST
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_tot_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_TotBind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x4
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x6 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x4))
       (HasType @x7 Prims.nat)
       ;; def=Pulse.Lib.Array.PtsTo.fsti(54,36-54,37); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
       (<
        (BoxInt_proj_0 @x7)
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Seq.Base.cons
           a
           (FStar.Pervasives.Native.option a @x0)
           (FStar.Pervasives.Native.Some a @x0 (FStar.Ghost.reveal a @x0 @x3))
           (FStar.Seq.Base.empty a (FStar.Pervasives.Native.option a @x0)))))))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(54,65-54,86); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
      (or
       label_1
       ;; def=Pulse.Lib.Array.PtsTo.fsti(54,65-54,86); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
       (BoxBool_proj_0
        (FStar.Pervasives.Native.uu___is_Some
         a
         @x0
         (FStar.Seq.Base.index
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Seq.Base.cons
           a
           (FStar.Pervasives.Native.option a @x0)
           (FStar.Pervasives.Native.Some a @x0 (FStar.Ghost.reveal a @x0 @x3))
           (FStar.Seq.Base.empty a (FStar.Pervasives.Native.option a @x0)))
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

; QUERY ID: (Pulse.Lib.Reference.Array.to_array, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; haseq for Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2))))
    :qid haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.Reference.ref a)
;   (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased a)
;   (arr: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p arr (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length arr == 1))
;   (__: Prims.unit)
;   (v': FStar.Seq.Base.seq a).
;   FStar.Seq.Base.length v' == FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v] ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length v' ==>
;       i < FStar.Seq.Base.length v' /\ i < FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v]
;   )
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Reference.Array.fst(35,2-35,15): st
; @Pulse.Lib.Reference.Array.fst(35,2-35,15): Tm_ST
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_tot_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_TotBind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x4
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x6 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x4))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq a @x0))
       ;; def=Pulse.Lib.Array.PtsTo.fsti(57,24-57,26); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
       (=
        (FStar.Seq.Base.length a @x0 @x8)
        (FStar.Seq.Base.length
         a
         (FStar.Pervasives.Native.option a @x0)
         (FStar.Seq.Base.cons
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Pervasives.Native.Some a @x0 (FStar.Ghost.reveal a @x0 @x3))
          (FStar.Seq.Base.empty a (FStar.Pervasives.Native.option a @x0))))))
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType @x9 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
          (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x8))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,18-59,42)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,18-59,23)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,18-59,23)
           (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x8))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,33-59,42)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,33-59,42)
           (<
            (BoxInt_proj_0 @x9)
            (BoxInt_proj_0
             (FStar.Seq.Base.length
              a
              (FStar.Pervasives.Native.option a @x0)
              (FStar.Seq.Base.cons
               a
               (FStar.Pervasives.Native.option a @x0)
               (FStar.Pervasives.Native.Some a @x0 (FStar.Ghost.reveal a @x0 @x3))
               (FStar.Seq.Base.empty a (FStar.Pervasives.Native.option a @x0)))))))))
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

; QUERY ID: (Pulse.Lib.Reference.Array.to_array, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; haseq for Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2))))
    :qid haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
(declare-fun Tm_refine_4bd0e9d356b2366b4efa84504ce207ff (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-28,25); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Seq.Base.cons
         @u2
         (FStar.Pervasives.Native.option @u2 @x3)
         (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
         (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(59,30-59,32); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
         (=
          (FStar.Pervasives.Native.Some
           @u2
           @x3
           (FStar.Seq.Base.index
            @u2
            @x3
            (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)
            @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Seq.Base.cons
            @u2
            (FStar.Pervasives.Native.option @u2 @x3)
            (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
            (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))
           @x6)))
        :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; haseq for Tm_refine_4bd0e9d356b2366b4efa84504ce207ff
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased a) (arr: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p arr (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length arr == 1)) (__: Prims.unit)
;   (_v'8: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _v'8 ==
;       FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v] /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _v'8 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _v'8 i) ==
;           FStar.Seq.Base.index seq![FStar.Pervasives.Native.Some v] i)))
;   (__: Prims.squash (FStar.Seq.Base.equal _v'8 seq![v])).
;   Pulse.Lib.Core.rewrites_to_p (Pulse.Lib.Reference.to_array_ghost r)
;     (Pulse.Lib.Reference.to_array_ghost r)
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fst(38,2-38,5): check_return
; @Pulse.Lib.Reference.Array.fst(38,2-38,5): Tm_Return
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): check_assert
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): check_assert
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_tot_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_TotBind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x4
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x6 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x4))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x9 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff a @x0 @x8 @x3))
       (HasType
        @x10
        (Prims.squash
         (FStar.Seq.Base.equal
          a
          @x0
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8)
          (FStar.Seq.Base.cons a @x0 (FStar.Ghost.reveal a @x0 @x3) (FStar.Seq.Base.empty a @x0))))))
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-34,27); use=Pulse.Lib.Reference.Array.fst(27,39-34,27)
      (or
       label_1
       ;; def=Pulse.Lib.Reference.Array.fst(27,39-34,27); use=Pulse.Lib.Reference.Array.fst(27,39-34,27)
       (Valid
        ;; def=Pulse.Lib.Reference.Array.fst(27,39-34,27); use=Pulse.Lib.Reference.Array.fst(27,39-34,27)
        (Pulse.Lib.Core.rewrites_to_p
         U_zero
         (Pulse.Lib.Array.Core.array a @x0)
         (Pulse.Lib.Reference.to_array_ghost a @x0 @x1)
         (Pulse.Lib.Reference.to_array_ghost a @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.to_array, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; haseq for Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2))))
    :qid haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
(declare-fun Tm_refine_4bd0e9d356b2366b4efa84504ce207ff (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-28,25); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Seq.Base.cons
         @u2
         (FStar.Pervasives.Native.option @u2 @x3)
         (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
         (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(59,30-59,32); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
         (=
          (FStar.Pervasives.Native.Some
           @u2
           @x3
           (FStar.Seq.Base.index
            @u2
            @x3
            (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)
            @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Seq.Base.cons
            @u2
            (FStar.Pervasives.Native.option @u2 @x3)
            (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
            (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))
           @x6)))
        :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; haseq for Tm_refine_4bd0e9d356b2366b4efa84504ce207ff
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased a) (arr: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p arr (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length arr == 1)) (__: Prims.unit)
;   (_v'8: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _v'8 ==
;       FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v] /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _v'8 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _v'8 i) ==
;           FStar.Seq.Base.index seq![FStar.Pervasives.Native.Some v] i)))
;   (__: Prims.squash (FStar.Seq.Base.equal _v'8 seq![v])).
;   Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) == 1
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fst(38,2-38,5): check_return
; @Pulse.Lib.Reference.Array.fst(38,2-38,5): Tm_Return
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): check_assert
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): check_assert
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_tot_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_TotBind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x4
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x6 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x4))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x9 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff a @x0 @x8 @x3))
       (HasType
        @x10
        (Prims.squash
         (FStar.Seq.Base.equal
          a
          @x0
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8)
          (FStar.Seq.Base.cons a @x0 (FStar.Ghost.reveal a @x0 @x3) (FStar.Seq.Base.empty a @x0))))))
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-34,27); use=Pulse.Lib.Reference.Array.fst(27,39-34,27)
      (or
       label_1
       ;; def=Pulse.Lib.Reference.Array.fst(27,39-34,27); use=Pulse.Lib.Reference.Array.fst(27,39-34,27)
       (=
        (Pulse.Lib.Array.Core.length a @x0 (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))
        (BoxInt 1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.to_array, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Array.PtsTo.pts_to (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Array.PtsTo.pts_to@tok (Universe) Term)
; [@@@ Pulse.Lib.Core.mkey]x: Pulse.Lib.Array.Core.array a -> s: FStar.Seq.Base.seq a   -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde (Universe) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.has_pts_to_array; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_4f22893ec5577e2f4e2f1fafcbeb22a3))
  :named @kick_partial_app_4f22893ec5577e2f4e2f1fafcbeb22a3))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.has_pts_to_larray; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_6f7aac62124990e164213420e69ee81d))
  :named @kick_partial_app_6f7aac62124990e164213420e69ee81d))
; interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u1))
     (and
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Array.Core.array @u1 @x2))
          (HasType @x4 PulseCore.FractionalPermission.perm)
          (HasType @x5 (FStar.Seq.Base.seq @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.2))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Array.Core.array @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.3))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Array.Core.array @u1 @x2))
          (HasType @x4 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u1)))
    :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde))
  :named Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10); use=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Array.PtsTo.pts_to@tok @u0)
     (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u0))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to@tok @u0))
    :qid function_token_typing_Pulse.Lib.Array.PtsTo.pts_to))
  :named function_token_typing_Pulse.Lib.Array.PtsTo.pts_to))
; Lemma: Pulse.Lib.Array.PtsTo.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to_timeless; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36); use=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36)
     (Valid
      ;; def=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36); use=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.Array.PtsTo.pts_to_timeless))
  :named lemma_Pulse.Lib.Array.PtsTo.pts_to_timeless))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10); use=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10); use=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3) @x4)
       (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.Array.PtsTo.pts_to.1))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to@tok @u0))
    :qid token_correspondence_Pulse.Lib.Array.PtsTo.pts_to))
  :named token_correspondence_Pulse.Lib.Array.PtsTo.pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10); use=Pulse.Lib.Array.PtsTo.fsti(31,4-31,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Array.PtsTo.pts_to))
  :named typing_Pulse.Lib.Array.PtsTo.pts_to))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; haseq for Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2))))
    :qid haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
(declare-fun Tm_refine_4bd0e9d356b2366b4efa84504ce207ff (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-28,25); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Seq.Base.cons
         @u2
         (FStar.Pervasives.Native.option @u2 @x3)
         (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
         (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(59,30-59,32); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
         (=
          (FStar.Pervasives.Native.Some
           @u2
           @x3
           (FStar.Seq.Base.index
            @u2
            @x3
            (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)
            @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Seq.Base.cons
            @u2
            (FStar.Pervasives.Native.option @u2 @x3)
            (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
            (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))
           @x6)))
        :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; haseq for Tm_refine_4bd0e9d356b2366b4efa84504ce207ff
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased a) (arr: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p arr (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length arr == 1)) (__: Prims.unit)
;   (_v'8: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _v'8 ==
;       FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v] /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _v'8 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _v'8 i) ==
;           FStar.Seq.Base.index seq![FStar.Pervasives.Native.Some v] i)))
;   (__: Prims.squash (FStar.Seq.Base.equal _v'8 seq![v])).
;   Pulse.Lib.Array.PtsTo.pts_to (Pulse.Lib.Reference.to_array_ghost r) _v'8 ==
;   Pulse.Lib.Array.PtsTo.pts_to (Pulse.Lib.Reference.to_array_ghost r) seq![v]
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x4
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x6 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x4))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x9 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff a @x0 @x8 @x3))
       (HasType
        @x10
        (Prims.squash
         (FStar.Seq.Base.equal
          a
          @x0
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8)
          (FStar.Seq.Base.cons a @x0 (FStar.Ghost.reveal a @x0 @x3) (FStar.Seq.Base.empty a @x0))))))
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-34,27); use=Pulse.Lib.Reference.Array.fst(27,39-36,53)
      (or
       label_1
       ;; def=Pulse.Lib.Reference.Array.fst(27,39-34,27); use=Pulse.Lib.Reference.Array.fst(27,39-36,53)
       (=
        (Pulse.Lib.Array.PtsTo.pts_to
         a
         @x0
         (Pulse.Lib.Reference.to_array_ghost a @x0 @x1)
         @x2
         (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8))
        (Pulse.Lib.Array.PtsTo.pts_to
         a
         @x0
         (Pulse.Lib.Reference.to_array_ghost a @x0 @x1)
         @x2
         (FStar.Seq.Base.cons a @x0 (FStar.Ghost.reveal a @x0 @x3) (FStar.Seq.Base.empty a @x0))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.to_array, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; haseq for Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2))))
    :qid haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
(declare-fun Tm_refine_4bd0e9d356b2366b4efa84504ce207ff (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-28,25); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Seq.Base.cons
         @u2
         (FStar.Pervasives.Native.option @u2 @x3)
         (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
         (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(59,30-59,32); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
         (=
          (FStar.Pervasives.Native.Some
           @u2
           @x3
           (FStar.Seq.Base.index
            @u2
            @x3
            (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)
            @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Seq.Base.cons
            @u2
            (FStar.Pervasives.Native.option @u2 @x3)
            (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
            (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))
           @x6)))
        :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; haseq for Tm_refine_4bd0e9d356b2366b4efa84504ce207ff
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))

; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased a) (arr: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p arr (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length arr == 1)) (__: Prims.unit)
;   (_v'8: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _v'8 ==
;       FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v] /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _v'8 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _v'8 i) ==
;           FStar.Seq.Base.index seq![FStar.Pervasives.Native.Some v] i)))
;   (__: Prims.squash (FStar.Seq.Base.equal _v'8 seq![v])) (__: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p __ (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length __ == 1)).
;   Pulse.Lib.Core.rewrites_to_p __ (Pulse.Lib.Reference.to_array_ghost r)
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fst(38,2-38,5): check_return
; @Pulse.Lib.Reference.Array.fst(38,2-38,5): Tm_Return
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): check_assert
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): check_assert
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_tot_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_TotBind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x4
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x6 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x4))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x9 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff a @x0 @x8 @x3))
       (HasType
        @x10
        (Prims.squash
         (FStar.Seq.Base.equal
          a
          @x0
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8)
          (FStar.Seq.Base.cons a @x0 (FStar.Ghost.reveal a @x0 @x3) (FStar.Seq.Base.empty a @x0)))))
       (HasType @x11 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x11
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x13 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x11)))
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-30,43); use=Pulse.Lib.Reference.Array.fst(27,39-30,43)
      (or
       label_1
       ;; def=Pulse.Lib.Reference.Array.fst(27,39-30,43); use=Pulse.Lib.Reference.Array.fst(27,39-30,43)
       (Valid
        ;; def=Pulse.Lib.Reference.Array.fst(27,39-30,43); use=Pulse.Lib.Reference.Array.fst(27,39-30,43)
        (Pulse.Lib.Core.rewrites_to_p
         U_zero
         (Pulse.Lib.Array.Core.array a @x0)
         @x11
         (Pulse.Lib.Reference.to_array_ghost a @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.to_array, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; haseq for Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2))))
    :qid haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
(declare-fun Tm_refine_4bd0e9d356b2366b4efa84504ce207ff (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-28,25); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Seq.Base.cons
         @u2
         (FStar.Pervasives.Native.option @u2 @x3)
         (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
         (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(59,30-59,32); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
         (=
          (FStar.Pervasives.Native.Some
           @u2
           @x3
           (FStar.Seq.Base.index
            @u2
            @x3
            (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)
            @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Seq.Base.cons
            @u2
            (FStar.Pervasives.Native.option @u2 @x3)
            (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
            (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))
           @x6)))
        :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; haseq for Tm_refine_4bd0e9d356b2366b4efa84504ce207ff
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))

; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased a) (arr: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p arr (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length arr == 1)) (__: Prims.unit)
;   (_v'8: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _v'8 ==
;       FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v] /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _v'8 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _v'8 i) ==
;           FStar.Seq.Base.index seq![FStar.Pervasives.Native.Some v] i)))
;   (__: Prims.squash (FStar.Seq.Base.equal _v'8 seq![v])) (__: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p __ (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length __ == 1)).
;   Pulse.Lib.Array.Core.length __ == 1
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fst(38,2-38,5): check_return
; @Pulse.Lib.Reference.Array.fst(38,2-38,5): Tm_Return
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): check_assert
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): check_assert
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_tot_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_TotBind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x4
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x6 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x4))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x9 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff a @x0 @x8 @x3))
       (HasType
        @x10
        (Prims.squash
         (FStar.Seq.Base.equal
          a
          @x0
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8)
          (FStar.Seq.Base.cons a @x0 (FStar.Ghost.reveal a @x0 @x3) (FStar.Seq.Base.empty a @x0)))))
       (HasType @x11 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x11
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x13 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x11)))
      ;; def=Pulse.Lib.Reference.Array.fst(29,21-32,31); use=Pulse.Lib.Reference.Array.fst(29,21-32,31)
      (or
       label_1
       ;; def=Pulse.Lib.Reference.Array.fst(29,21-32,31); use=Pulse.Lib.Reference.Array.fst(29,21-32,31)
       (= (Pulse.Lib.Array.Core.length a @x0 @x11) (BoxInt 1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.to_array, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_kinding_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named refinement_interpretation_Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
; haseq for Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(167,23-167,31); use=Pulse.Lib.Reference.Array.fst(34,12-34,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 @u0 @x1 @x2))))
    :qid haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
  :named haseqTm_refine_bdd6b77f9aac0a5417dd23806b9307a7))
(declare-fun Tm_refine_4bd0e9d356b2366b4efa84504ce207ff (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_kinding_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(27,39-28,25); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Seq.Base.cons
         @u2
         (FStar.Pervasives.Native.option @u2 @x3)
         (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
         (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(59,30-59,32); use=Pulse.Lib.Reference.Array.fst(35,2-35,11)
         (=
          (FStar.Pervasives.Native.Some
           @u2
           @x3
           (FStar.Seq.Base.index
            @u2
            @x3
            (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)
            @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Seq.Base.cons
            @u2
            (FStar.Pervasives.Native.option @u2 @x3)
            (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5))
            (FStar.Seq.Base.empty @u2 (FStar.Pervasives.Native.option @u2 @x3)))
           @x6)))
        :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named refinement_interpretation_Tm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; haseq for Tm_refine_4bd0e9d356b2366b4efa84504ce207ff
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(58,6-59,47); use=Pulse.Lib.Reference.Array.fst(27,39-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
  :named haseqTm_refine_4bd0e9d356b2366b4efa84504ce207ff))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased a) (arr: Pulse.Lib.Array.Core.array a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p arr (Pulse.Lib.Reference.to_array_ghost r)))
;   (__: Prims.squash (Pulse.Lib.Array.Core.length arr == 1)) (__: Prims.unit)
;   (_v'8: FStar.Ghost.erased (FStar.Seq.Base.seq a))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _v'8 ==
;       FStar.Seq.Base.length seq![FStar.Pervasives.Native.Some v] /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _v'8 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _v'8 i) ==
;           FStar.Seq.Base.index seq![FStar.Pervasives.Native.Some v] i))).
;   FStar.Seq.Base.equal _v'8 seq![v]
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): check_assert
; @Pulse.Lib.Reference.Array.fst(37,2-37,45): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): check_assert
; @Pulse.Lib.Reference.Array.fst(36,2-36,56): Tm_ProofHintWithBinders
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(35,2-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): check_tot_bind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_TotBind
; @Pulse.Lib.Reference.Array.fst(33,1-38,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (Pulse.Lib.Array.Core.array a @x0)
          @x4
          (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))))
       (HasType @x6 (Tm_refine_bdd6b77f9aac0a5417dd23806b9307a7 a @x0 @x4))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x9 (Tm_refine_4bd0e9d356b2366b4efa84504ce207ff a @x0 @x8 @x3)))
      ;; def=Pulse.Lib.Reference.Array.fst(27,57-37,43); use=Pulse.Lib.Reference.Array.fst(27,57-37,43)
      (or
       label_1
       ;; def=Pulse.Lib.Reference.Array.fst(27,57-37,43); use=Pulse.Lib.Reference.Array.fst(27,57-37,43)
       (Valid
        ;; def=Pulse.Lib.Reference.Array.fst(27,57-37,43); use=Pulse.Lib.Reference.Array.fst(27,57-37,43)
        (FStar.Seq.Base.equal
         a
         @x0
         (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8)
         (FStar.Seq.Base.cons a @x0 (FStar.Ghost.reveal a @x0 @x3) (FStar.Seq.Base.empty a @x0))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.to_array, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b19cb4b129d683a8c1c4d023588186bf (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fsti(40,34-40,36); use=Pulse.Lib.Reference.Array.fsti(40,34-40,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fsti(40,34-40,36); use=Pulse.Lib.Reference.Array.fsti(40,34-40,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fsti(40,34-40,36); use=Pulse.Lib.Reference.Array.fsti(40,34-40,36)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; haseq for Tm_refine_b19cb4b129d683a8c1c4d023588186bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fsti(40,34-40,36); use=Pulse.Lib.Reference.Array.fsti(40,34-40,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2))))
    :qid haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.Reference.ref a)
;   (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq a)
;   (__: Prims.squash (FStar.Seq.Base.length v == 1)).
;   0 < FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fsti(41,12-41,15): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Reference.Array.fsti(36,0-41,38): post_hint_typing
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType @x4 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf a @x0 @x3)))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.Array.fsti(41,28-41,33)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.Array.fsti(41,28-41,33)
       (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x3)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Star_Dot (Term Term) Term)
; Constructor
(declare-fun Pulse.Class.PtsTo.Frac (Universe Term Term Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Frac_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Class.PtsTo.Frac_@_1 (Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Frac_@a (Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Frac_@f (Term) Term)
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
(declare-fun Pulse.Class.PtsTo.frac (Universe Term) Term)
; token
(declare-fun Pulse.Class.PtsTo.frac@tok (Universe) Term)
; Constructor
(declare-fun Pulse.Class.PtsTo.has_pts_to (Universe Universe Term Term) Term)
; token
(declare-fun Pulse.Class.PtsTo.has_pts_to@tok (Universe Universe) Term)
(declare-fun
 Pulse.Class.PtsTo.op_Bar_Subtraction_Greater
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun Pulse.Class.PtsTo.pts_to (Universe Universe Term) Term)
(declare-fun Pulse.Class.PtsTo.pts_to@tok (Universe Universe) Term)
(declare-fun Pulse.Class.PtsTo.pts_to_frac (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Array.PtsTo.has_pts_to_array (Universe Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 (Universe Universe Term) Term)
(declare-fun Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 (Term Universe Term Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 (Universe Universe Term Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 (Universe Universe) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_52192ccf60b005b8beaea0609420ebda (Term Term Universe Universe) Term)
; p: p -> _: frac a -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_68c5247a85ffe06dab8dc698579262a7 (Term Universe Term Universe) Term)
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
(define-fun is-Pulse.Class.PtsTo.Frac ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 171)
  (=
   __@x0
   (Pulse.Class.PtsTo.Frac
    (Pulse.Class.PtsTo.Frac_@0 __@x0)
    (Pulse.Class.PtsTo.Frac_@a __@x0)
    (Pulse.Class.PtsTo.Frac_@f __@x0)
    (Pulse.Class.PtsTo.Frac_@_1 __@x0)))))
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
; interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x1 @u2 @x3 @u4))
     (and
      ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          (HasType @x7 (Pulse.Class.PtsTo.frac @u2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7.1))
      (IsTotFun @x0)
      ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7.2))
      ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x1 @u2 @x3 @u4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7))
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
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 171 (Term_constr_id (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)))
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Pulse.Class.PtsTo.Frac))
  :named constructor_distinct_Pulse.Class.PtsTo.Frac))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 164 (Term_constr_id (Pulse.Class.PtsTo.frac @u0 @x1)))
    :pattern ((Pulse.Class.PtsTo.frac @u0 @x1))
    :qid constructor_distinct_Pulse.Class.PtsTo.frac))
  :named constructor_distinct_Pulse.Class.PtsTo.frac))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)
      (Pulse.Class.PtsTo.frac @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 PulseCore.FractionalPermission.perm)
      (HasTypeFuel @u0 @x4 @x5)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)
       (Pulse.Class.PtsTo.frac @u1 @x5)))
    :qid data_elim_Pulse.Class.PtsTo.Frac))
  :named data_elim_Pulse.Class.PtsTo.Frac))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 PulseCore.FractionalPermission.perm)
      (HasTypeFuel @u0 @x4 @x2))
     (HasTypeFuel @u0 (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4) (Pulse.Class.PtsTo.frac @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4) (Pulse.Class.PtsTo.frac @u1 @x2)))
    :qid data_typing_intro_Pulse.Class.PtsTo.Frac@tok))
  :named data_typing_intro_Pulse.Class.PtsTo.Frac@tok))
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
; Equation for Pulse.Class.PtsTo.op_Bar_Subtraction_Greater
;;; Fact-ids: Name Pulse.Class.PtsTo.op_Bar_Subtraction_Greater; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(21,6-21,9); use=Pulse.Class.PtsTo.fst(21,6-21,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.Class.PtsTo.op_Bar_Subtraction_Greater @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2) @x3) @x4) @x5)
       (BoxReal 1.0))
      @x6))
    :pattern ((Pulse.Class.PtsTo.op_Bar_Subtraction_Greater @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_Pulse.Class.PtsTo.op_Bar_Subtraction_Greater))
  :named equation_Pulse.Class.PtsTo.op_Bar_Subtraction_Greater))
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
; Equation for Pulse.Class.PtsTo.pts_to_frac
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(38,9-38,20); use=Pulse.Class.PtsTo.fst(38,9-38,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.pts_to_frac @u0 @u1 @x2 @x3 @x4)
     (Pulse.Class.PtsTo.Mkhas_pts_to
      @u0
      @u1
      @x2
      (Pulse.Class.PtsTo.frac @u1 @x3)
      (Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x2 @u1 @x3 @u0 @x4)))
    :pattern ((Pulse.Class.PtsTo.pts_to_frac @u0 @u1 @x2 @x3 @x4))
    :qid equation_Pulse.Class.PtsTo.pts_to_frac))
  :named equation_Pulse.Class.PtsTo.pts_to_frac))
; Equation for Pulse.Lib.Array.PtsTo.has_pts_to_array
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.has_pts_to_array; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(34,9-34,25); use=Pulse.Lib.Array.PtsTo.fsti(34,9-34,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.Array.PtsTo.has_pts_to_array @u0 @x1)
     (Pulse.Class.PtsTo.Mkhas_pts_to
      U_zero
      @u0
      (Pulse.Lib.Array.Core.array @u0 @x1)
      (FStar.Seq.Base.seq @u0 @x1)
      (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1)))
    :pattern ((Pulse.Lib.Array.PtsTo.has_pts_to_array @u0 @x1))
    :qid equation_Pulse.Lib.Array.PtsTo.has_pts_to_array))
  :named equation_Pulse.Lib.Array.PtsTo.has_pts_to_array))
; fresh token
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe))
   (! (= 165 (Term_constr_id (Pulse.Class.PtsTo.frac@tok @u0)))
    :pattern ((Pulse.Class.PtsTo.frac@tok @u0))
    :qid fresh_token_Pulse.Class.PtsTo.frac@tok))
  :named fresh_token_Pulse.Class.PtsTo.frac@tok))
; fresh token
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 102 (Term_constr_id (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1)))
    :pattern ((Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1))
    :qid fresh_token_Pulse.Class.PtsTo.has_pts_to@tok))
  :named fresh_token_Pulse.Class.PtsTo.has_pts_to@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Class.PtsTo.frac @u2 @x3))
     (and
      (is-Pulse.Class.PtsTo.Frac @x1)
      (= @u2 (Pulse.Class.PtsTo.Frac_@0 @x1))
      (= @x3 (Pulse.Class.PtsTo.Frac_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Class.PtsTo.frac @u2 @x3)))
    :qid fuel_guarded_inversion_Pulse.Class.PtsTo.frac))
  :named fuel_guarded_inversion_Pulse.Class.PtsTo.frac))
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
; interpretation_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(39,36-39,59); use=Pulse.Class.PtsTo.fst(39,36-39,59)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@u6 Universe) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x3 @u4 @x5 @u6 @x7) @x0) @x1)
      @x2)
     (let ((@lb8 @x2))
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u6 @u4) @x3)
           @x5)
          @x7)
         @x0)
        (FStar.Real.op_Star_Dot @x1 (Pulse.Class.PtsTo.Frac_@f @lb8)))
       (Pulse.Class.PtsTo.Frac_@_1 @lb8))))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x3 @u4 @x5 @u6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46))
  :named interpretation_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46))
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! (and
   ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Pulse.Class.PtsTo.frac@tok @u0))
     :pattern ((Pulse.Class.PtsTo.frac@tok @u0))
     :qid kinding_Pulse.Class.PtsTo.frac@tok))
   ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Pulse.Class.PtsTo.frac @u0 @x1) (Tm_type @u0)))
     :pattern ((Pulse.Class.PtsTo.frac @u0 @x1))
     :qid kinding_Pulse.Class.PtsTo.frac@tok.1)))
  :named kinding_Pulse.Class.PtsTo.frac@tok))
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
; kinding_Tm_arrow_68c5247a85ffe06dab8dc698579262a7
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType
     (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x0 @u1 @x2 @u3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x0 @u1 @x2 @u3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u1))))
    :qid kinding_Tm_arrow_68c5247a85ffe06dab8dc698579262a7))
  :named kinding_Tm_arrow_68c5247a85ffe06dab8dc698579262a7))
; kinding_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u0)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u0)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)))))
    :qid kinding_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde))
  :named kinding_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde))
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
;;; Fact-ids: Name FStar.Real.op_Star_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(38,6-38,8); use=FStar.Real.fsti(38,6-38,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Star_Dot @x0 @x1) (BoxReal (* (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Star_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Star_Dot))
  :named primitive_FStar.Real.op_Star_Dot))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Class.PtsTo.Frac_@0 (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)) @u0)
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Class.PtsTo.Frac_@0))
  :named projection_inverse_Pulse.Class.PtsTo.Frac_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Class.PtsTo.Frac_@_1 (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)) @x3)
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Class.PtsTo.Frac_@_1))
  :named projection_inverse_Pulse.Class.PtsTo.Frac_@_1))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Class.PtsTo.Frac_@a (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)) @x1)
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Class.PtsTo.Frac_@a))
  :named projection_inverse_Pulse.Class.PtsTo.Frac_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Class.PtsTo.Frac_@f (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)) @x2)
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Class.PtsTo.Frac_@f))
  :named projection_inverse_Pulse.Class.PtsTo.Frac_@f))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)
      (Pulse.Class.PtsTo.frac @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)
       (Pulse.Class.PtsTo.frac @u1 @x5)))
    :qid subterm_ordering_Pulse.Class.PtsTo.Frac))
  :named subterm_ordering_Pulse.Class.PtsTo.Frac))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Pulse.Class.PtsTo.frac@tok @u0) @x1) (Pulse.Class.PtsTo.frac @u0 @x1))
    :pattern ((ApplyTT (Pulse.Class.PtsTo.frac@tok @u0) @x1))
    :pattern ((Pulse.Class.PtsTo.frac @u0 @x1))
    :qid token_correspondence_Pulse.Class.PtsTo.frac@tok))
  :named token_correspondence_Pulse.Class.PtsTo.frac@tok))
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
;;; Fact-ids: Name FStar.Real.op_Star_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(38,6-38,8); use=FStar.Real.fsti(38,6-38,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Star_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Star_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Star_Dot))
  :named typing_FStar.Real.op_Star_Dot))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.op_Bar_Subtraction_Greater; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(21,6-21,9); use=Pulse.Class.PtsTo.fst(21,6-21,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
      (HasType @x5 @x2)
      (HasType @x6 @x3))
     (HasType
      (Pulse.Class.PtsTo.op_Bar_Subtraction_Greater @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Class.PtsTo.op_Bar_Subtraction_Greater @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.Class.PtsTo.op_Bar_Subtraction_Greater))
  :named typing_Pulse.Class.PtsTo.op_Bar_Subtraction_Greater))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(38,9-38,20); use=Pulse.Class.PtsTo.fst(38,9-38,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)))
     (HasType
      (Pulse.Class.PtsTo.pts_to_frac @u0 @u1 @x2 @x3 @x4)
      (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 (Pulse.Class.PtsTo.frac @u1 @x3))))
    :pattern ((Pulse.Class.PtsTo.pts_to_frac @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Class.PtsTo.pts_to_frac))
  :named typing_Pulse.Class.PtsTo.pts_to_frac))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.has_pts_to_array; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(34,9-34,25); use=Pulse.Lib.Array.PtsTo.fsti(34,9-34,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.Array.PtsTo.has_pts_to_array @u0 @x1)
      (Pulse.Class.PtsTo.has_pts_to
       U_zero
       @u0
       (Pulse.Lib.Array.Core.array @u0 @x1)
       (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Pulse.Lib.Array.PtsTo.has_pts_to_array @u0 @x1))
    :qid typing_Pulse.Lib.Array.PtsTo.has_pts_to_array))
  :named typing_Pulse.Lib.Array.PtsTo.has_pts_to_array))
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
; typing_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(39,36-39,59); use=Pulse.Class.PtsTo.fst(39,36-39,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x0 @u1 @x2 @u3 @x4)
     (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x0 @u1 @x2 @u3 @x4))
    :qid typing_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46))
  :named typing_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b19cb4b129d683a8c1c4d023588186bf (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fsti(40,34-40,36); use=Pulse.Lib.Reference.Array.fsti(40,34-40,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fsti(40,34-40,36); use=Pulse.Lib.Reference.Array.fsti(40,34-40,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fsti(40,34-40,36); use=Pulse.Lib.Reference.Array.fsti(40,34-40,36)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; haseq for Tm_refine_b19cb4b129d683a8c1c4d023588186bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fsti(40,34-40,36); use=Pulse.Lib.Reference.Array.fsti(40,34-40,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2))))
    :qid haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
; Encoding query formula : forall (a: Type).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (r: Pulse.Lib.Reference.ref a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (p: PulseCore.FractionalPermission.perm).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (v: FStar.Seq.Base.seq a) (any_result: Pulse.Lib.Array.Core.array a).
;         Pulse.Lib.Reference.to_array_ghost r == any_result ==>
;         (forall (ghost_result: Prims.nat).
;             FStar.SizeT.fits ghost_result ==>
;             Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) == ghost_result ==>
;             (forall (any_result: Prims.prop).
;                 Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) == 1 ==
;                 any_result ==>
;                 (forall (any_result: Pulse.Lib.Core.slprop).
;                     Pulse.Lib.Core.pure (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost
;                               r) ==
;                         1) ==
;                     any_result ==>
;                     (forall (any_result: Pulse.Lib.Core.slprop).
;                         Pulse.Lib.Reference.to_array_ghost r |-> Pulse.Class.PtsTo.Frac p v **
;                         Pulse.Lib.Core.pure (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost
;                                   r) ==
;                             1) ==
;                         any_result ==>
;                         (forall (x: Prims.squash (FStar.Seq.Base.length v == 1)).
;                             (* - Could not prove post-condition *) 0 < FStar.Seq.Base.length v)))))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Reference.Array.return_to_array’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Reference.Array.fsti(36,0-41,38); use=Pulse.Lib.Reference.Array.fsti(36,0-41,38)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type a))
      ;; def=Pulse.Lib.Reference.Array.fsti(37,28-41,15); use=Pulse.Lib.Reference.Array.fsti(37,28-41,15)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
         ;; def=Pulse.Lib.Reference.Array.fsti(37,42-41,15); use=Pulse.Lib.Reference.Array.fsti(37,42-41,15)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 PulseCore.FractionalPermission.perm)
            ;; def=Pulse.Lib.Reference.Array.fsti(37,57-41,15); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
            (forall ((@x3 Term) (@x4 Term))
             (! (implies
               (and
                (HasType @x3 (FStar.Seq.Base.seq a @x0))
                (HasType @x4 (Pulse.Lib.Array.Core.array a @x0))
                ;; def=Pulse.Lib.Array.Core.fsti(35,22-35,23); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                (= (Pulse.Lib.Reference.to_array_ghost a @x0 @x1) @x4))
               ;; def=Prims.fst(453,36-453,100); use=Pulse.Lib.Reference.Array.fsti(39,17-39,23)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.nat)
                   ;; def=Prims.fst(453,63-453,80); use=Pulse.Lib.Reference.Array.fsti(39,17-39,23)
                   (Valid
                    ;; def=Prims.fst(453,63-453,80); use=Pulse.Lib.Reference.Array.fsti(39,17-39,23)
                    (FStar.SizeT.fits @x5))
                   ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                   (=
                    (Pulse.Lib.Array.Core.length
                     a
                     @x0
                     (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))
                    @x5))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.prop)
                      ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                      (=
                       (Prims.eq2
                        U_zero
                        Prims.nat
                        (Pulse.Lib.Array.Core.length
                         a
                         @x0
                         (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))
                        (BoxInt 1))
                       @x6))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Pulse.Lib.Core.slprop)
                         ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                         (=
                          (Pulse.Lib.Core.pure
                           (Prims.eq2
                            U_zero
                            Prims.nat
                            (Pulse.Lib.Array.Core.length
                             a
                             @x0
                             (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))
                            (BoxInt 1)))
                          @x7))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Pulse.Lib.Core.slprop)
                            ;; def=Pulse.Lib.Core.fsti(459,5-459,8); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                            (=
                             (Pulse.Lib.Core.op_Star_Star
                              (Pulse.Class.PtsTo.op_Bar_Subtraction_Greater
                               U_zero
                               a
                               (Pulse.Lib.Array.Core.array a @x0)
                               (Pulse.Class.PtsTo.frac a (FStar.Seq.Base.seq a @x0))
                               (Pulse.Class.PtsTo.pts_to_frac
                                U_zero
                                a
                                (Pulse.Lib.Array.Core.array a @x0)
                                (FStar.Seq.Base.seq a @x0)
                                (Pulse.Lib.Array.PtsTo.has_pts_to_array a @x0))
                               (Pulse.Lib.Reference.to_array_ghost a @x0 @x1)
                               (Pulse.Class.PtsTo.Frac a (FStar.Seq.Base.seq a @x0) @x2 @x3))
                              (Pulse.Lib.Core.pure
                               (Prims.eq2
                                U_zero
                                Prims.nat
                                (Pulse.Lib.Array.Core.length
                                 a
                                 @x0
                                 (Pulse.Lib.Reference.to_array_ghost a @x0 @x1))
                                (BoxInt 1))))
                             @x8))
                           ;; def=Pulse.Lib.Reference.Array.fsti(37,57-41,15); use=Pulse.Lib.Reference.Array.fsti(37,57-41,15)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType @x9 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf a @x0 @x3))
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.Array.fsti(41,36-41,37)
                              (or
                               label_1
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.Array.fsti(41,12-41,15)
                               (<
                                (BoxInt_proj_0 (BoxInt 0))
                                (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x3)))))
                             :qid @query.8)))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5)))
                 :qid @query.4)))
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

; QUERY ID: (Pulse.Lib.Reference.Array.return_to_array, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b19cb4b129d683a8c1c4d023588186bf (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; haseq for Tm_refine_b19cb4b129d683a8c1c4d023588186bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2))))
    :qid haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.Reference.ref a)
;   (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq a)
;   (__: Prims.squash (FStar.Seq.Base.length v == 1)).
;   0 < FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fst(47,12-47,15): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.return_to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType @x4 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf a @x0 @x3)))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.Array.fst(47,28-47,33)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.Array.fst(47,28-47,33)
       (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x3)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.return_to_array, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; haseq for Tm_refine_7bb4ceffde82cabea492a49735a0f8c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
(declare-fun Tm_refine_f859e32b39e85cbfd0ea151403920b8a (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; haseq for Tm_refine_f859e32b39e85cbfd0ea151403920b8a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
(declare-fun Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Array.PtsTo.fsti(48,37-48,38)
      (=
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(49,6-50,46); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(50,22-50,24); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
         (=
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x4)
           @x6)
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x5 @x6))))
        :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; haseq for Tm_refine_03ea851a5aa1409c37e9ab0695344ca8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq a)
;   (__: Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) == 1))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) ==
;       FStar.Seq.Base.length v)) (__: Prims.unit)
;   (_s8: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _s8 == FStar.Seq.Base.length v /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s8 ==>
;           FStar.Seq.Base.index _s8 i == FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i)))).
;   FStar.Seq.Base.length _s8 == 1 == (FStar.Seq.Base.length v == 1)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.return_to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType @x4 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 a @x0 @x1))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a a @x0 @x1 @x3))
       (HasType @x7 Prims.unit)
       (HasType
        @x8
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x9 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 a @x0 @x8 @x3)))
      ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-51,22)
      (or
       label_1
       ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-51,22)
       (=
        (Prims.eq2
         U_zero
         Prims.nat
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x8))
         (BoxInt 1))
        (Prims.eq2 U_zero Prims.nat (FStar.Seq.Base.length a @x0 @x3) (BoxInt 1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.return_to_array, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; haseq for Tm_refine_7bb4ceffde82cabea492a49735a0f8c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
(declare-fun Tm_refine_f859e32b39e85cbfd0ea151403920b8a (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; haseq for Tm_refine_f859e32b39e85cbfd0ea151403920b8a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
(declare-fun Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Array.PtsTo.fsti(48,37-48,38)
      (=
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(49,6-50,46); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(50,22-50,24); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
         (=
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x4)
           @x6)
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x5 @x6))))
        :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; haseq for Tm_refine_03ea851a5aa1409c37e9ab0695344ca8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq a)
;   (__: Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) == 1))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) ==
;       FStar.Seq.Base.length v)) (__: Prims.unit)
;   (_s8: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _s8 == FStar.Seq.Base.length v /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s8 ==>
;           FStar.Seq.Base.index _s8 i == FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i)))).
;   FStar.Seq.Base.length _s8 == 1 /\ Some? (FStar.Seq.Base.index _s8 0)
; Context: While encoding a query
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): st
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): Tm_ST
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): Tm_Return
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.return_to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType @x4 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 a @x0 @x1))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a a @x0 @x1 @x3))
       (HasType @x7 Prims.unit)
       (HasType
        @x8
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x9 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 a @x0 @x8 @x3)))
      ;; def=Pulse.Lib.Reference.fsti(173,33-173,58); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
      (and
       ;; def=Pulse.Lib.Reference.fsti(173,33-173,34); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
       (or
        label_1
        ;; def=Pulse.Lib.Reference.fsti(173,33-173,34); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
        (=
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x8))
         (BoxInt 1)))
       ;; def=Pulse.Lib.Reference.fsti(173,57-173,58); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
       (or
        label_2
        ;; def=Pulse.Lib.Reference.fsti(173,57-173,58); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
        (BoxBool_proj_0
         (FStar.Pervasives.Native.uu___is_Some
          a
          @x0
          (FStar.Seq.Base.index
           a
           (FStar.Pervasives.Native.option a @x0)
           (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x8)
           (BoxInt 0)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.return_to_array, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; haseq for Tm_refine_7bb4ceffde82cabea492a49735a0f8c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
(declare-fun Tm_refine_f859e32b39e85cbfd0ea151403920b8a (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; haseq for Tm_refine_f859e32b39e85cbfd0ea151403920b8a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
(declare-fun Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Array.PtsTo.fsti(48,37-48,38)
      (=
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(49,6-50,46); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(50,22-50,24); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
         (=
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x4)
           @x6)
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x5 @x6))))
        :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; haseq for Tm_refine_03ea851a5aa1409c37e9ab0695344ca8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
(declare-fun Tm_refine_b19cb4b129d683a8c1c4d023588186bf (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; haseq for Tm_refine_b19cb4b129d683a8c1c4d023588186bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2))))
    :qid haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq a)
;   (__: Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) == 1))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) ==
;       FStar.Seq.Base.length v)) (__: Prims.unit)
;   (_s8: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _s8 == FStar.Seq.Base.length v /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s8 ==>
;           FStar.Seq.Base.index _s8 i == FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i))))
;   (__: Prims.squash (FStar.Seq.Base.length v == 1)) (v0: a).
;   0 < FStar.Seq.Base.length _s8
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): st
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): Tm_ST
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): Tm_Return
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.return_to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType @x4 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 a @x0 @x1))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a a @x0 @x1 @x3))
       (HasType @x7 Prims.unit)
       (HasType
        @x8
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x9 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 a @x0 @x8 @x3))
       (HasType @x10 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf a @x0 @x3))
       (HasType @x11 @x0))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.fsti(175,55-175,60)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.fsti(175,55-175,60)
       (<
        (BoxInt_proj_0 (BoxInt 0))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x8))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.return_to_array, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; haseq for Tm_refine_7bb4ceffde82cabea492a49735a0f8c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
(declare-fun Tm_refine_f859e32b39e85cbfd0ea151403920b8a (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; haseq for Tm_refine_f859e32b39e85cbfd0ea151403920b8a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
(declare-fun Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Array.PtsTo.fsti(48,37-48,38)
      (=
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(49,6-50,46); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(50,22-50,24); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
         (=
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x4)
           @x6)
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x5 @x6))))
        :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; haseq for Tm_refine_03ea851a5aa1409c37e9ab0695344ca8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
(declare-fun Tm_refine_b19cb4b129d683a8c1c4d023588186bf (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; haseq for Tm_refine_b19cb4b129d683a8c1c4d023588186bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2))))
    :qid haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq a)
;   (__: Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) == 1))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) ==
;       FStar.Seq.Base.length v)) (__: Prims.unit)
;   (_s8: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _s8 == FStar.Seq.Base.length v /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s8 ==>
;           FStar.Seq.Base.index _s8 i == FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i))))
;   (__: Prims.squash (FStar.Seq.Base.length v == 1)) (v0: a).
;   0 < FStar.Seq.Base.length _s8
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): st
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): Tm_ST
; @Pulse.Lib.Reference.Array.fst(51,2-51,24): Tm_Return
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(50,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): check_bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_Bind
; @Pulse.Lib.Reference.Array.fst(49,2-51,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.return_to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType @x4 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 a @x0 @x1))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a a @x0 @x1 @x3))
       (HasType @x7 Prims.unit)
       (HasType
        @x8
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x9 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 a @x0 @x8 @x3))
       (HasType @x10 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf a @x0 @x3))
       (HasType @x11 @x0))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.fsti(175,55-175,60)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Reference.fsti(175,55-175,60)
       (<
        (BoxInt_proj_0 (BoxInt 0))
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x8))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.return_to_array, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Reference.pts_to (Universe Term Term Term Term) Term)
; Lemma: Pulse.Lib.Reference.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.Reference.pts_to_timeless; Namespace Pulse.Lib.Reference
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1))
     ;; def=Pulse.Lib.Reference.fsti(46,10-46,36); use=Pulse.Lib.Reference.fsti(46,10-46,36)
     (Valid
      ;; def=Pulse.Lib.Reference.fsti(46,10-46,36); use=Pulse.Lib.Reference.fsti(46,10-46,36)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Reference.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Reference.pts_to @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.Reference.pts_to_timeless))
  :named lemma_Pulse.Lib.Reference.pts_to_timeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Reference.pts_to; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(35,4-35,10); use=Pulse.Lib.Reference.fsti(35,4-35,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.Reference.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Reference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Reference.pts_to))
  :named typing_Pulse.Lib.Reference.pts_to))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_kinding_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named refinement_interpretation_Tm_refine_7bb4ceffde82cabea492a49735a0f8c5))
; haseq for Tm_refine_7bb4ceffde82cabea492a49735a0f8c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-45,47); use=Pulse.Lib.Reference.Array.fst(43,46-45,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
  :named haseqTm_refine_7bb4ceffde82cabea492a49735a0f8c5))
(declare-fun Tm_refine_f859e32b39e85cbfd0ea151403920b8a (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_kinding_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 (Pulse.Lib.Reference.to_array_ghost @u2 @x3 @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named refinement_interpretation_Tm_refine_f859e32b39e85cbfd0ea151403920b8a))
; haseq for Tm_refine_f859e32b39e85cbfd0ea151403920b8a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(43,46-49,30); use=Pulse.Lib.Reference.Array.fst(43,46-49,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f859e32b39e85cbfd0ea151403920b8a @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
  :named haseqTm_refine_f859e32b39e85cbfd0ea151403920b8a))
(declare-fun Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_kinding_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Array.PtsTo.fsti(48,37-48,38)
      (=
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x4))
       (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(49,6-50,46); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(50,22-50,24); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
         (=
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x4)
           @x6)
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x5 @x6))))
        :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named refinement_interpretation_Tm_refine_03ea851a5aa1409c37e9ab0695344ca8))
; haseq for Tm_refine_03ea851a5aa1409c37e9ab0695344ca8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(47,4-50,47); use=Pulse.Lib.Reference.Array.fst(50,2-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
  :named haseqTm_refine_03ea851a5aa1409c37e9ab0695344ca8))
(declare-fun Tm_refine_b19cb4b129d683a8c1c4d023588186bf (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_kinding_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named refinement_interpretation_Tm_refine_b19cb4b129d683a8c1c4d023588186bf))
; haseq for Tm_refine_b19cb4b129d683a8c1c4d023588186bf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.Array.fst(46,34-46,36); use=Pulse.Lib.Reference.Array.fst(46,34-46,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b19cb4b129d683a8c1c4d023588186bf @u0 @x1 @x2))))
    :qid haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
  :named haseqTm_refine_b19cb4b129d683a8c1c4d023588186bf))
(declare-fun Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(175,28-175,76); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e))
  :named refinement_kinding_Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(175,28-175,76); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Reference.fsti(175,28-175,76); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
      (=
       (FStar.Seq.Base.index
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x4)
        (BoxInt 0))
       (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Ghost.reveal @u2 @x3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e))
  :named refinement_interpretation_Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e))
; haseq for Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(175,28-175,76); use=Pulse.Lib.Reference.Array.fst(43,46-51,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1e4b04bffd43ae246b6e7d5fe79d710e))
  :named haseqTm_refine_1e4b04bffd43ae246b6e7d5fe79d710e))
; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Reference.ref a) (p: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq a)
;   (__: Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) == 1))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.Lib.Array.Core.length (Pulse.Lib.Reference.to_array_ghost r) ==
;       FStar.Seq.Base.length v)) (__: Prims.unit)
;   (_s8: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _s8 == FStar.Seq.Base.length v /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s8 ==>
;           FStar.Seq.Base.index _s8 i == FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i))))
;   (__: Prims.squash (FStar.Seq.Base.length v == 1)) (_v011: FStar.Ghost.erased a)
;   (__: Prims.squash (FStar.Seq.Base.index _s8 0 == FStar.Pervasives.Native.Some _v011)).
;   Pulse.Lib.Reference.pts_to r _v011 == Pulse.Lib.Reference.pts_to r (FStar.Seq.Base.index v 0)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Reference.Array.return_to_array] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Reference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType @x4 (Tm_refine_7bb4ceffde82cabea492a49735a0f8c5 a @x0 @x1))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_f859e32b39e85cbfd0ea151403920b8a a @x0 @x1 @x3))
       (HasType @x7 Prims.unit)
       (HasType
        @x8
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x9 (Tm_refine_03ea851a5aa1409c37e9ab0695344ca8 a @x0 @x8 @x3))
       (HasType @x10 (Tm_refine_b19cb4b129d683a8c1c4d023588186bf a @x0 @x3))
       (HasType @x11 (FStar.Ghost.erased a @x0))
       (HasType @x12 (Tm_refine_1e4b04bffd43ae246b6e7d5fe79d710e a @x0 @x8 @x11)))
      ;; def=Pulse.Lib.Reference.Array.fst(43,46-47,37); use=Pulse.Lib.Reference.Array.fst(43,46-51,24)
      (or
       label_1
       ;; def=Pulse.Lib.Reference.Array.fst(43,46-47,37); use=Pulse.Lib.Reference.Array.fst(43,46-51,24)
       (=
        (Pulse.Lib.Reference.pts_to a @x0 @x1 @x2 (FStar.Ghost.reveal a @x0 @x11))
        (Pulse.Lib.Reference.pts_to a @x0 @x1 @x2 (FStar.Seq.Base.index a @x0 @x3 (BoxInt 0))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Reference.Array.return_to_array, 7)
; STATUS: unsat
