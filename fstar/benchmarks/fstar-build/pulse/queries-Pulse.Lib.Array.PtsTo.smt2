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
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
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
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Array.Core.array (Universe Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (elt: Type)
;   (a: Pulse.Lib.Array.Core.array elt)
;   (p: PulseCore.FractionalPermission.perm)
;   (s: FStar.Seq.Base.seq elt).
;   (* - Could not prove post-condition *)
;   forall (s': FStar.Seq.Base.seq (FStar.Pervasives.Native.option elt)).
;     (* - Could not prove post-condition *)
;     FStar.Seq.Base.length s == FStar.Seq.Base.length s' ==>
;     (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length s' ==>
;         i < FStar.Seq.Base.length s /\
;         (forall (any_result: Prims.nat).
;             i == any_result ==>
;             (forall (any_result: elt).
;                 FStar.Seq.Base.index s i == any_result ==>
;                 (forall (any_result: FStar.Pervasives.Native.option elt).
;                     FStar.Pervasives.Native.Some (FStar.Seq.Base.index s i) == any_result ==>
;                     i < FStar.Seq.Base.length s'))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,2-31,84); use=Pulse.Lib.Array.PtsTo.fst(29,2-31,84)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
          ;; def=Pulse.Lib.Array.PtsTo.fst(30,13-30,42); use=Pulse.Lib.Array.PtsTo.fst(30,13-30,42)
          (=
           (FStar.Seq.Base.length a @x0 @x3)
           (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x4)))
         ;; def=Pulse.Lib.Array.PtsTo.fst(30,12-31,84); use=Pulse.Lib.Array.PtsTo.fst(30,12-31,84)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.nat)
             ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
             (<
              (BoxInt_proj_0 @x5)
              (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x4))))
            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,83)
            (and
             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,63-31,64)
             (or
              label_1
              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,63-31,64)
              (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x3))))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,83)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.nat)
                 ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,83)
                 (= @x5 @x6))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,83)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 @x0)
                    ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,83)
                    (= (FStar.Seq.Base.index a @x0 @x3 @x5) @x7))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,83)
                   (forall ((@x8 Term))
                    (! (implies
                      (and
                       (HasType @x8 (FStar.Pervasives.Native.option a @x0))
                       ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,83)
                       (=
                        (FStar.Pervasives.Native.Some a @x0 (FStar.Seq.Base.index a @x0 @x3 @x5))
                        @x8))
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,82-31,83)
                      (or
                       label_2
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,82-31,83)
                       (<
                        (BoxInt_proj_0 @x5)
                        (BoxInt_proj_0
                         (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x4)))))
                     :qid @query.5)))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.pts_to, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Pulse.Lib.Array.Core.pts_to_mask (Universe Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Tm_abs_032ef891304092b8cfbd982f0db3dbc7 (Universe Term Term Term) Term)
(declare-fun Tm_abs_54399434ab2fbdb38d469d569e9e1d52 () Term)
(declare-fun Tm_abs_dee827422684542230a0ca1e11945ebc (Universe Term Term Term Term) Term)
; i: Prims.nat -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 () Term)
; s: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t) -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_cbf2673442f6f39e5f8853dc54494acf (Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(103,13-103,16); use=FStar.BitVector.fsti(103,9-103,17)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (and
      ;; def=FStar.BitVector.fsti(103,13-103,16); use=FStar.BitVector.fsti(103,9-103,17)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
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
; interpretation_Tm_arrow_cbf2673442f6f39e5f8853dc54494acf
;;; Fact-ids: Name Pulse.Lib.Array.Core.pts_to_uninit; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(49,86-49,104); use=Pulse.Lib.Array.Core.fsti(52,2-52,9)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cbf2673442f6f39e5f8853dc54494acf @u1 @x2))
     (and
      ;; def=Pulse.Lib.Array.Core.fsti(49,86-49,104); use=Pulse.Lib.Array.Core.fsti(52,2-52,9)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Seq.Base.seq @u1 (FStar.Pervasives.Native.option @u1 @x2)))
         (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Array.Core_interpretation_Tm_arrow_cbf2673442f6f39e5f8853dc54494acf.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cbf2673442f6f39e5f8853dc54494acf @u1 @x2)))
    :qid Pulse.Lib.Array.Core_interpretation_Tm_arrow_cbf2673442f6f39e5f8853dc54494acf))
  :named Pulse.Lib.Array.Core_interpretation_Tm_arrow_cbf2673442f6f39e5f8853dc54494acf))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; interpretation_Tm_abs_032ef891304092b8cfbd982f0db3dbc7
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_LessThan
        @x0
        (FStar.Seq.Base.length @u1 (FStar.Pervasives.Native.option @u1 @x2) @x3)))
      (Prims.eq2
       @u1
       (FStar.Pervasives.Native.option @u1 @x2)
       (FStar.Pervasives.Native.Some @u1 @x2 (FStar.Seq.Base.index @u1 @x2 @x4 @x0))
       (FStar.Seq.Base.index @u1 (FStar.Pervasives.Native.option @u1 @x2) @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_032ef891304092b8cfbd982f0db3dbc7))
  :named interpretation_Tm_abs_032ef891304092b8cfbd982f0db3dbc7))
; interpretation_Tm_abs_54399434ab2fbdb38d469d569e9e1d52
;;; Fact-ids: Name Pulse.Lib.Array.Core.pts_to_uninit; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(52,39-52,43); use=Pulse.Lib.Array.Core.fsti(52,39-52,43)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_54399434ab2fbdb38d469d569e9e1d52 @x0) Prims.l_True)
    :pattern ((ApplyTT Tm_abs_54399434ab2fbdb38d469d569e9e1d52 @x0))
    :qid interpretation_Tm_abs_54399434ab2fbdb38d469d569e9e1d52))
  :named interpretation_Tm_abs_54399434ab2fbdb38d469d569e9e1d52))
; interpretation_Tm_abs_dee827422684542230a0ca1e11945ebc
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-31,84); use=Pulse.Lib.Array.PtsTo.fst(29,38-31,84)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_dee827422684542230a0ca1e11945ebc @u1 @x2 @x3 @x4 @x5) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Array.Core.pts_to_mask @u1 @x2 @x3 @x4 @x0 Tm_abs_54399434ab2fbdb38d469d569e9e1d52)
      (Pulse.Lib.Core.pure
       (Prims.l_and
        (Prims.eq2
         U_zero
         Prims.nat
         (FStar.Seq.Base.length @u1 @x2 @x5)
         (FStar.Seq.Base.length @u1 (FStar.Pervasives.Native.option @u1 @x2) @x0))
        (Prims.l_Forall U_zero Prims.nat (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 @u1 @x2 @x0 @x5))))))
    :pattern ((ApplyTT (Tm_abs_dee827422684542230a0ca1e11945ebc @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_dee827422684542230a0ca1e11945ebc))
  :named interpretation_Tm_abs_dee827422684542230a0ca1e11945ebc))
; kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! (HasType Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 (Tm_type U_zero))
  :named kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall U_zero Prims.nat (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 @u0 @x1 @x2 @x3)))
     ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 Prims.nat)
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
         (<
          (BoxInt_proj_0 @x4)
          (BoxInt_proj_0 (FStar.Seq.Base.length @u0 (FStar.Pervasives.Native.option @u0 @x1) @x2))))
        ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
        (=
         (FStar.Pervasives.Native.Some @u0 @x1 (FStar.Seq.Base.index @u0 @x1 @x3 @x4))
         (FStar.Seq.Base.index @u0 (FStar.Pervasives.Native.option @u0 @x1) @x2 @x4)))
       :qid l_quant_interp_a385bafacc1b08dccfead37d4a6793ea.1)))
    :pattern
     ((Valid
       (Prims.l_Forall U_zero Prims.nat (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_a385bafacc1b08dccfead37d4a6793ea))
  :named l_quant_interp_a385bafacc1b08dccfead37d4a6793ea))
; Lemma: Pulse.Lib.Array.Core.pts_to_mask_timeless
;;; Fact-ids: Name Pulse.Lib.Array.Core.pts_to_mask_timeless; Namespace Pulse.Lib.Array.Core
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 (FStar.Seq.Base.seq @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      (HasType @x5 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
     ;; def=Pulse.Lib.Array.Core.fsti(71,10-71,46); use=Pulse.Lib.Array.Core.fsti(71,10-71,46)
     (Valid
      ;; def=Pulse.Lib.Array.Core.fsti(71,10-71,46); use=Pulse.Lib.Array.Core.fsti(71,10-71,46)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Array.Core.pts_to_mask @u0 @x1 @x2 @x3 @x4 @x5))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Array.Core.pts_to_mask @u0 @x1 @x2 @x3 @x4 @x5)))
    :qid lemma_Pulse.Lib.Array.Core.pts_to_mask_timeless))
  :named lemma_Pulse.Lib.Array.Core.pts_to_mask_timeless))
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
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid typing_Prims.op_LessThan))
  :named typing_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Array.Core.pts_to_mask; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(49,4-49,15); use=Pulse.Lib.Array.Core.fsti(49,4-49,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 (FStar.Seq.Base.seq @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      (HasType @x5 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
     (HasType (Pulse.Lib.Array.Core.pts_to_mask @u0 @x1 @x2 @x3 @x4 @x5) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Array.Core.pts_to_mask @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.Array.Core.pts_to_mask))
  :named typing_Pulse.Lib.Array.Core.pts_to_mask))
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
; typing_Tm_abs_032ef891304092b8cfbd982f0db3dbc7
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 @u0 @x1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_032ef891304092b8cfbd982f0db3dbc7 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_032ef891304092b8cfbd982f0db3dbc7))
  :named typing_Tm_abs_032ef891304092b8cfbd982f0db3dbc7))
; typing_Tm_abs_54399434ab2fbdb38d469d569e9e1d52
;;; Fact-ids: Name Pulse.Lib.Array.Core.pts_to_uninit; Namespace Pulse.Lib.Array.Core
(assert
 (! (HasType Tm_abs_54399434ab2fbdb38d469d569e9e1d52 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
  :named typing_Tm_abs_54399434ab2fbdb38d469d569e9e1d52))
; typing_Tm_abs_dee827422684542230a0ca1e11945ebc
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-31,84); use=Pulse.Lib.Array.PtsTo.fst(29,38-31,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_dee827422684542230a0ca1e11945ebc @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_cbf2673442f6f39e5f8853dc54494acf @u0 @x1))
    :pattern ((Tm_abs_dee827422684542230a0ca1e11945ebc @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_dee827422684542230a0ca1e11945ebc))
  :named typing_Tm_abs_dee827422684542230a0ca1e11945ebc))
(push) ;; push{1
; universe local constant
(declare-fun uu___26 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




















; Encoding query formula : forall (a: Type)
;   (_: Pulse.Lib.Array.Core.array a)
;   (_: PulseCore.FractionalPermission.perm)
;   (_: FStar.Seq.Base.seq a).
;   (* - Could not prove post-condition *)
;   (forall (s': FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)).
;       (* - Could not prove post-condition *)
;       FStar.Seq.Base.length _ == FStar.Seq.Base.length s' ==>
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length s' ==>
;           i < FStar.Seq.Base.length _ /\
;           (forall (any_result: Prims.nat).
;               i == any_result ==>
;               (forall (any_result: a).
;                   FStar.Seq.Base.index _ i == any_result ==>
;                   (forall (any_result: FStar.Pervasives.Native.option a).
;                       FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) == any_result ==>
;                       i < FStar.Seq.Base.length s'))))) /\
;   (forall (any_result:
;       (_: FStar.Seq.Base.seq (FStar.Pervasives.Native.option a) -> Pulse.Lib.Core.slprop)).
;       (fun s' ->
;           Pulse.Lib.Array.Core.pts_to_mask _ s' (fun _ -> Prims.l_True) **
;           Pulse.Lib.Core.pure (FStar.Seq.Base.length _ == FStar.Seq.Base.length s' /\
;               (forall (i: Prims.nat).
;                   i < FStar.Seq.Base.length s' ==>
;                   FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) ==
;                   FStar.Seq.Base.index s' i))) ==
;       any_result ==>
;       (forall (x: FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)).
;           (* - Could not prove post-condition *)
;           (FStar.Seq.Base.length _ == FStar.Seq.Base.length x ==>
;             (forall (i: Prims.nat).
;                 i < FStar.Seq.Base.length x ==>
;                 i < FStar.Seq.Base.length _ /\
;                 (forall (any_result: Prims.nat).
;                     i == any_result ==>
;                     (forall (any_result: a).
;                         FStar.Seq.Base.index _ i == any_result ==>
;                         (forall (any_result: FStar.Pervasives.Native.option a).
;                             FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) == any_result ==>
;                             i < FStar.Seq.Base.length x))))) /\
;           (forall (any_result: Prims.prop).
;               (FStar.Seq.Base.length _ == FStar.Seq.Base.length x) /\
;               (forall (i: Prims.nat).
;                   i < FStar.Seq.Base.length x ==>
;                   FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) ==
;                   FStar.Seq.Base.index x i) ==
;               any_result ==>
;               (forall (any_result: Pulse.Lib.Core.slprop).
;                   Pulse.Lib.Core.pure (FStar.Seq.Base.length _ == FStar.Seq.Base.length x /\
;                       (forall (i: Prims.nat).
;                           i < FStar.Seq.Base.length x ==>
;                           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) ==
;                           FStar.Seq.Base.index x i)) ==
;                   any_result ==>
;                   (FStar.Seq.Base.length _ == FStar.Seq.Base.length x ==>
;                     (forall (i: Prims.nat).
;                         i < FStar.Seq.Base.length x ==>
;                         i < FStar.Seq.Base.length _ /\
;                         (forall (any_result: Prims.nat).
;                             i == any_result ==>
;                             (forall (any_result: a).
;                                 FStar.Seq.Base.index _ i == any_result ==>
;                                 (forall (any_result: FStar.Pervasives.Native.option a).
;                                     FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) ==
;                                     any_result ==>
;                                     i < FStar.Seq.Base.length x))))) /\
;                   (forall (any_result: Prims.prop).
;                       (FStar.Seq.Base.length _ == FStar.Seq.Base.length x) /\
;                       (forall (i: Prims.nat).
;                           i < FStar.Seq.Base.length x ==>
;                           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) ==
;                           FStar.Seq.Base.index x i) ==
;                       any_result ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop).
;                           Pulse.Lib.Core.pure (FStar.Seq.Base.length _ == FStar.Seq.Base.length x /\
;                               (forall (i: Prims.nat).
;                                   i < FStar.Seq.Base.length x ==>
;                                   FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) ==
;                                   FStar.Seq.Base.index x i)) ==
;                           any_result ==>
;                           FStar.Seq.Base.length _ == FStar.Seq.Base.length x ==>
;                           (forall (i: Prims.nat).
;                               i < FStar.Seq.Base.length x ==>
;                               i < FStar.Seq.Base.length _ /\
;                               (forall (any_result: Prims.nat).
;                                   i == any_result ==>
;                                   (forall (any_result: a).
;                                       FStar.Seq.Base.index _ i == any_result ==>
;                                       (forall (any_result: FStar.Pervasives.Native.option a).
;                                           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _ i) ==
;                                           any_result ==>
;                                           i < FStar.Seq.Base.length x))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_send_pts_to’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___26))
       (HasType @x1 (Pulse.Lib.Array.Core.array uu___26 @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq uu___26 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
      (and
       ;; def=Pulse.Lib.Array.PtsTo.fst(33,25-33,50); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (FStar.Seq.Base.seq uu___26 (FStar.Pervasives.Native.option uu___26 @x0)))
           ;; def=Pulse.Lib.Array.PtsTo.fst(30,13-30,42); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
           (=
            (FStar.Seq.Base.length uu___26 @x0 @x3)
            (FStar.Seq.Base.length uu___26 (FStar.Pervasives.Native.option uu___26 @x0) @x4)))
          ;; def=Pulse.Lib.Array.PtsTo.fst(30,12-31,84); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.nat)
              ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
              (<
               (BoxInt_proj_0 @x5)
               (BoxInt_proj_0
                (FStar.Seq.Base.length uu___26 (FStar.Pervasives.Native.option uu___26 @x0) @x4))))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
             (and
              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,63-31,64)
              (or
               label_1
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
               (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___26 @x0 @x3))))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.nat)
                  ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                  (= @x5 @x6))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 @x0)
                     ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                     (= (FStar.Seq.Base.index uu___26 @x0 @x3 @x5) @x7))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 (FStar.Pervasives.Native.option uu___26 @x0))
                        ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                        (=
                         (FStar.Pervasives.Native.Some
                          uu___26
                          @x0
                          (FStar.Seq.Base.index uu___26 @x0 @x3 @x5))
                         @x8))
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,82-31,83)
                       (or
                        label_2
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                        (<
                         (BoxInt_proj_0 @x5)
                         (BoxInt_proj_0
                          (FStar.Seq.Base.length
                           uu___26
                           (FStar.Pervasives.Native.option uu___26 @x0)
                           @x4)))))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_arrow_cbf2673442f6f39e5f8853dc54494acf uu___26 @x0))
           ;; def=Pulse.Lib.Send.fsti(209,28-209,29); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
           (= (Tm_abs_dee827422684542230a0ca1e11945ebc uu___26 @x0 @x1 @x2 @x3) @x4))
          ;; def=Pulse.Lib.Array.PtsTo.fst(33,25-33,50); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (FStar.Seq.Base.seq uu___26 (FStar.Pervasives.Native.option uu___26 @x0)))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
             (and
              (implies
               ;; def=Pulse.Lib.Array.PtsTo.fst(30,13-30,42); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
               (=
                (FStar.Seq.Base.length uu___26 @x0 @x3)
                (FStar.Seq.Base.length uu___26 (FStar.Pervasives.Native.option uu___26 @x0) @x5))
               ;; def=Pulse.Lib.Array.PtsTo.fst(30,12-31,84); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 Prims.nat)
                   ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                   (<
                    (BoxInt_proj_0 @x6)
                    (BoxInt_proj_0
                     (FStar.Seq.Base.length uu___26 (FStar.Pervasives.Native.option uu___26 @x0) @x5))))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                  (and
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,63-31,64)
                   (or
                    label_3
                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                    (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (FStar.Seq.Base.length uu___26 @x0 @x3))))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 Prims.nat)
                       ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                       (= @x6 @x7))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 @x0)
                          ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                          (= (FStar.Seq.Base.index uu___26 @x0 @x3 @x6) @x8))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 (FStar.Pervasives.Native.option uu___26 @x0))
                             ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                             (=
                              (FStar.Pervasives.Native.Some
                               uu___26
                               @x0
                               (FStar.Seq.Base.index uu___26 @x0 @x3 @x6))
                              @x9))
                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,82-31,83)
                            (or
                             label_4
                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                             (<
                              (BoxInt_proj_0 @x6)
                              (BoxInt_proj_0
                               (FStar.Seq.Base.length
                                uu___26
                                (FStar.Pervasives.Native.option uu___26 @x0)
                                @x5)))))
                           :qid @query.11)))
                        :qid @query.10)))
                     :qid @query.9))))
                 :qid @query.8)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.prop)
                  ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                  (=
                   (Prims.l_and
                    (Prims.eq2
                     U_zero
                     Prims.nat
                     (FStar.Seq.Base.length uu___26 @x0 @x3)
                     (FStar.Seq.Base.length uu___26 (FStar.Pervasives.Native.option uu___26 @x0) @x5))
                    (Prims.l_Forall
                     U_zero
                     Prims.nat
                     (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 uu___26 @x0 @x5 @x3)))
                   @x6))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Pulse.Lib.Core.slprop)
                     ;; def=Pulse.Lib.Send.fsti(208,24-208,25); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                     (=
                      (Pulse.Lib.Core.pure
                       (Prims.l_and
                        (Prims.eq2
                         U_zero
                         Prims.nat
                         (FStar.Seq.Base.length uu___26 @x0 @x3)
                         (FStar.Seq.Base.length
                          uu___26
                          (FStar.Pervasives.Native.option uu___26 @x0)
                          @x5))
                        (Prims.l_Forall
                         U_zero
                         Prims.nat
                         (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 uu___26 @x0 @x5 @x3))))
                      @x7))
                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                    (and
                     (implies
                      ;; def=Pulse.Lib.Array.PtsTo.fst(30,13-30,42); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                      (=
                       (FStar.Seq.Base.length uu___26 @x0 @x3)
                       (FStar.Seq.Base.length
                        uu___26
                        (FStar.Pervasives.Native.option uu___26 @x0)
                        @x5))
                      ;; def=Pulse.Lib.Array.PtsTo.fst(30,12-31,84); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.nat)
                          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                          (<
                           (BoxInt_proj_0 @x8)
                           (BoxInt_proj_0
                            (FStar.Seq.Base.length
                             uu___26
                             (FStar.Pervasives.Native.option uu___26 @x0)
                             @x5))))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                         (and
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,63-31,64)
                          (or
                           label_5
                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                           (<
                            (BoxInt_proj_0 @x8)
                            (BoxInt_proj_0 (FStar.Seq.Base.length uu___26 @x0 @x3))))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.nat)
                              ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                              (= @x8 @x9))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 @x0)
                                 ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                 (= (FStar.Seq.Base.index uu___26 @x0 @x3 @x8) @x10))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 (FStar.Pervasives.Native.option uu___26 @x0))
                                    ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                    (=
                                     (FStar.Pervasives.Native.Some
                                      uu___26
                                      @x0
                                      (FStar.Seq.Base.index uu___26 @x0 @x3 @x8))
                                     @x11))
                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,82-31,83)
                                   (or
                                    label_6
                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                    (<
                                     (BoxInt_proj_0 @x8)
                                     (BoxInt_proj_0
                                      (FStar.Seq.Base.length
                                       uu___26
                                       (FStar.Pervasives.Native.option uu___26 @x0)
                                       @x5)))))
                                  :qid @query.17)))
                               :qid @query.16)))
                            :qid @query.15))))
                        :qid @query.14)))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 Prims.prop)
                         ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                         (=
                          (Prims.l_and
                           (Prims.eq2
                            U_zero
                            Prims.nat
                            (FStar.Seq.Base.length uu___26 @x0 @x3)
                            (FStar.Seq.Base.length
                             uu___26
                             (FStar.Pervasives.Native.option uu___26 @x0)
                             @x5))
                           (Prims.l_Forall
                            U_zero
                            Prims.nat
                            (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 uu___26 @x0 @x5 @x3)))
                          @x8))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 Pulse.Lib.Core.slprop)
                            ;; def=Pulse.Lib.Send.fsti(206,27-206,28); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                            (=
                             (Pulse.Lib.Core.pure
                              (Prims.l_and
                               (Prims.eq2
                                U_zero
                                Prims.nat
                                (FStar.Seq.Base.length uu___26 @x0 @x3)
                                (FStar.Seq.Base.length
                                 uu___26
                                 (FStar.Pervasives.Native.option uu___26 @x0)
                                 @x5))
                               (Prims.l_Forall
                                U_zero
                                Prims.nat
                                (Tm_abs_032ef891304092b8cfbd982f0db3dbc7 uu___26 @x0 @x5 @x3))))
                             @x9)
                            ;; def=Pulse.Lib.Array.PtsTo.fst(30,13-30,42); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                            (=
                             (FStar.Seq.Base.length uu___26 @x0 @x3)
                             (FStar.Seq.Base.length
                              uu___26
                              (FStar.Pervasives.Native.option uu___26 @x0)
                              @x5)))
                           ;; def=Pulse.Lib.Array.PtsTo.fst(33,25-33,50); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.nat)
                               ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                               (<
                                (BoxInt_proj_0 @x10)
                                (BoxInt_proj_0
                                 (FStar.Seq.Base.length
                                  uu___26
                                  (FStar.Pervasives.Native.option uu___26 @x0)
                                  @x5))))
                              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                              (and
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,63-31,64)
                               (or
                                label_7
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                (<
                                 (BoxInt_proj_0 @x10)
                                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___26 @x0 @x3))))
                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                               (forall ((@x11 Term))
                                (! (implies
                                  (and
                                   (HasType @x11 Prims.nat)
                                   ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                   (= @x10 @x11))
                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (and
                                      (HasType @x12 @x0)
                                      ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                      (= (FStar.Seq.Base.index uu___26 @x0 @x3 @x10) @x12))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 (FStar.Pervasives.Native.option uu___26 @x0))
                                         ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                         (=
                                          (FStar.Pervasives.Native.Some
                                           uu___26
                                           @x0
                                           (FStar.Seq.Base.index uu___26 @x0 @x3 @x10))
                                          @x13))
                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(31,82-31,83)
                                        (or
                                         label_8
                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(33,25-33,50)
                                         (<
                                          (BoxInt_proj_0 @x10)
                                          (BoxInt_proj_0
                                           (FStar.Seq.Base.length
                                            uu___26
                                            (FStar.Pervasives.Native.option uu___26 @x0)
                                            @x5)))))
                                       :qid @query.23)))
                                    :qid @query.22)))
                                 :qid @query.21))))
                             :qid @query.20)))
                          :qid @query.19)))
                       :qid @query.18))))
                   :qid @query.13)))
                :qid @query.12))))
            :qid @query.7)))
         :qid @query.6))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.is_send_pts_to, 1)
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
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__: Prims.unit)
;   (s: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)).
;   FStar.Seq.Base.length s == FStar.Seq.Base.length v ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length s ==> i < FStar.Seq.Base.length s /\ i < FStar.Seq.Base.length v)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fsti(46,22-50,47): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Array.PtsTo.fsti(44,0-50,47): post_hint_typing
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       ;; def=Pulse.Lib.Array.PtsTo.fsti(48,23-48,25); use=Pulse.Lib.Array.PtsTo.fsti(48,23-48,25)
       (=
        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5)
        (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3))))
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27); use=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,12-50,40)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,12-50,17)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,12-50,17)
           (<
            (BoxInt_proj_0 @x6)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,31-50,40)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,31-50,40)
           (<
            (BoxInt_proj_0 @x6)
            (BoxInt_proj_0
             (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3)))))))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.0, 1)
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
; Encoding query formula : forall (t: Type).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (arr: Pulse.Lib.Array.Core.array t).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (f: PulseCore.FractionalPermission.perm).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (v: FStar.Ghost.erased (FStar.Seq.Base.seq t)) (x: Prims.unit).
;         (* - Could not prove post-condition *)
;         forall (s: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)).
;           (* - Could not prove post-condition *)
;           FStar.Seq.Base.length s == FStar.Seq.Base.length v ==>
;           (forall (i: Prims.nat).
;               i < FStar.Seq.Base.length s ==>
;               i < FStar.Seq.Base.length s /\
;               (forall (any_result: Prims.nat).
;                   i == any_result ==>
;                   (forall (any_result: FStar.Pervasives.Native.option t).
;                       FStar.Seq.Base.index s i == any_result ==>
;                       (forall (any_result: FStar.Seq.Base.seq t).
;                           v == any_result ==> i < FStar.Seq.Base.length v))))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Array.PtsTo.to_mask’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Array.PtsTo.fsti(44,0-50,47); use=Pulse.Lib.Array.PtsTo.fsti(44,0-50,47)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type a))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(44,26-50,47); use=Pulse.Lib.Array.PtsTo.fsti(44,26-50,47)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(44,42-50,47); use=Pulse.Lib.Array.PtsTo.fsti(44,42-50,47)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 PulseCore.FractionalPermission.perm)
            ;; def=Pulse.Lib.Array.PtsTo.fsti(44,59-50,47); use=Pulse.Lib.Array.PtsTo.fsti(44,59-50,47)
            (forall ((@x3 Term) (@x4 Term))
             (! (implies
               (and
                (HasType @x3 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
                (HasType @x4 Prims.unit))
               ;; def=Pulse.Lib.Array.PtsTo.fsti(46,22-50,47); use=Pulse.Lib.Array.PtsTo.fsti(46,22-50,47)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
                   ;; def=Pulse.Lib.Array.PtsTo.fsti(48,23-48,25); use=Pulse.Lib.Array.PtsTo.fsti(48,23-48,25)
                   (=
                    (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5)
                    (FStar.Seq.Base.length
                     a
                     @x0
                     (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3))))
                  ;; def=Pulse.Lib.Array.PtsTo.fsti(48,9-50,47); use=Pulse.Lib.Array.PtsTo.fsti(48,9-50,47)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.nat)
                      ;; def=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27); use=Pulse.Lib.Array.PtsTo.fsti(49,26-49,27)
                      (<
                       (BoxInt_proj_0 @x6)
                       (BoxInt_proj_0
                        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5))))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fsti(49,24-50,45)
                     (and
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,20-50,21)
                      (or
                       label_1
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,20-50,21)
                       (<
                        (BoxInt_proj_0 @x6)
                        (BoxInt_proj_0
                         (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5))))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(49,24-50,45)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Prims.nat)
                          ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Array.PtsTo.fsti(49,24-50,45)
                          (= @x6 @x7))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(49,24-50,45)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 (FStar.Pervasives.Native.option a @x0))
                             ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Array.PtsTo.fsti(49,24-50,45)
                             (=
                              (FStar.Seq.Base.index a (FStar.Pervasives.Native.option a @x0) @x5 @x6)
                              @x8))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(49,24-50,45)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 (FStar.Seq.Base.seq a @x0))
                                ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=Pulse.Lib.Array.PtsTo.fsti(49,24-50,45)
                                (= (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3) @x9))
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,43-50,44)
                               (or
                                label_2
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(50,43-50,44)
                                (<
                                 (BoxInt_proj_0 @x6)
                                 (BoxInt_proj_0
                                  (FStar.Seq.Base.length
                                   a
                                   @x0
                                   (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3))))))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.to_mask, 1)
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
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__: Prims.unit)
;   (s: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)).
;   FStar.Seq.Base.length s == FStar.Seq.Base.length v ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length s ==> i < FStar.Seq.Base.length s /\ i < FStar.Seq.Base.length v)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(37,22-41,47): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.to_mask] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x4 Prims.unit)
       (HasType @x5 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       ;; def=Pulse.Lib.Array.PtsTo.fst(39,23-39,25); use=Pulse.Lib.Array.PtsTo.fst(39,23-39,25)
       (=
        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5)
        (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3))))
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(40,26-40,27); use=Pulse.Lib.Array.PtsTo.fst(40,26-40,27)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,40)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,17)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,17)
           (<
            (BoxInt_proj_0 @x6)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x5))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,31-41,40)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,31-41,40)
           (<
            (BoxInt_proj_0 @x6)
            (BoxInt_proj_0
             (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3)))))))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.to_mask, 2)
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
(declare-fun Tm_refine_a24dbacd4bd00cddbf61e734979070b2 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named refinement_kinding_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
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
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
; haseq for Tm_refine_a24dbacd4bd00cddbf61e734979070b2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named haseqTm_refine_a24dbacd4bd00cddbf61e734979070b2))
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length v == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i) == FStar.Seq.Base.index _s'4 i))).
;   FStar.Seq.Base.length _s'4 == FStar.Seq.Base.length v /\
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length _s'4 ==>
;       FStar.Seq.Base.index _s'4 i == FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i))
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): check_return
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): check_assert
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.to_mask] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 a @x0 @x3 @x4)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
      (and
       ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
       (or
        label_1
        ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
        (=
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x4))
         (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3))))
       ;; def=Pulse.Lib.Array.PtsTo.fst(40,6-41,46); use=Pulse.Lib.Array.PtsTo.fst(40,6-41,46)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.nat)
           ;; def=Pulse.Lib.Array.PtsTo.fst(40,26-40,27); use=Pulse.Lib.Array.PtsTo.fst(40,26-40,27)
           (<
            (BoxInt_proj_0 @x6)
            (BoxInt_proj_0
             (FStar.Seq.Base.length
              a
              (FStar.Pervasives.Native.option a @x0)
              (FStar.Ghost.reveal
               a
               (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))
               @x4)))))
          ;; def=Pulse.Lib.Array.PtsTo.fst(41,22-41,24); use=Pulse.Lib.Array.PtsTo.fst(41,22-41,24)
          (or
           label_2
           ;; def=Pulse.Lib.Array.PtsTo.fst(41,22-41,24); use=Pulse.Lib.Array.PtsTo.fst(41,22-41,24)
           (=
            (FStar.Seq.Base.index
             a
             (FStar.Pervasives.Native.option a @x0)
             (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x4)
             @x6)
            (FStar.Pervasives.Native.Some
             a
             @x0
             (FStar.Seq.Base.index a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3) @x6)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.to_mask, 3)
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
(declare-fun Tm_refine_a24dbacd4bd00cddbf61e734979070b2 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named refinement_kinding_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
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
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
; haseq for Tm_refine_a24dbacd4bd00cddbf61e734979070b2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named haseqTm_refine_a24dbacd4bd00cddbf61e734979070b2))
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length v == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i) == FStar.Seq.Base.index _s'4 i)))
;   (__: Prims.unit)
;   (s: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)).
;   FStar.Seq.Base.length s == FStar.Seq.Base.length v ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length s ==> i < FStar.Seq.Base.length s /\ i < FStar.Seq.Base.length v)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): check_return
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): check_assert
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.to_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       ;; def=Pulse.Lib.Array.PtsTo.fst(39,23-39,25); use=Pulse.Lib.Array.PtsTo.fst(39,23-39,25)
       (=
        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x7)
        (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3))))
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(40,26-40,27); use=Pulse.Lib.Array.PtsTo.fst(40,26-40,27)
          (<
           (BoxInt_proj_0 @x8)
           (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x7))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,40)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,17)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,17)
           (<
            (BoxInt_proj_0 @x8)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x7))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,31-41,40)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,31-41,40)
           (<
            (BoxInt_proj_0 @x8)
            (BoxInt_proj_0
             (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3)))))))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.to_mask, 4)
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
(declare-fun Tm_refine_a24dbacd4bd00cddbf61e734979070b2 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named refinement_kinding_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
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
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
; haseq for Tm_refine_a24dbacd4bd00cddbf61e734979070b2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named haseqTm_refine_a24dbacd4bd00cddbf61e734979070b2))
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length v == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i) == FStar.Seq.Base.index _s'4 i)))
;   (__: Prims.unit)
;   (s: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)).
;   FStar.Seq.Base.length s == FStar.Seq.Base.length v ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length s ==> i < FStar.Seq.Base.length s /\ i < FStar.Seq.Base.length v)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): check_return
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): check_assert
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.to_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       ;; def=Pulse.Lib.Array.PtsTo.fst(39,23-39,25); use=Pulse.Lib.Array.PtsTo.fst(39,23-39,25)
       (=
        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x7)
        (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3))))
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(40,26-40,27); use=Pulse.Lib.Array.PtsTo.fst(40,26-40,27)
          (<
           (BoxInt_proj_0 @x8)
           (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x7))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,40)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,17)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,12-41,17)
           (<
            (BoxInt_proj_0 @x8)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x7))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,31-41,40)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(41,31-41,40)
           (<
            (BoxInt_proj_0 @x8)
            (BoxInt_proj_0
             (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3)))))))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.to_mask, 5)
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
(declare-fun Tm_refine_a24dbacd4bd00cddbf61e734979070b2 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named refinement_kinding_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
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
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named refinement_interpretation_Tm_refine_a24dbacd4bd00cddbf61e734979070b2))
; haseq for Tm_refine_a24dbacd4bd00cddbf61e734979070b2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-43,24); use=Pulse.Lib.Array.PtsTo.fst(29,19-43,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a24dbacd4bd00cddbf61e734979070b2))
  :named haseqTm_refine_a24dbacd4bd00cddbf61e734979070b2))
(declare-fun Tm_refine_899727538f22ed51609c91f0b4a70cc9 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_899727538f22ed51609c91f0b4a70cc9 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_899727538f22ed51609c91f0b4a70cc9 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_899727538f22ed51609c91f0b4a70cc9))
  :named refinement_kinding_Tm_refine_899727538f22ed51609c91f0b4a70cc9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_899727538f22ed51609c91f0b4a70cc9 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
      (=
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x4))
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(40,6-41,46); use=Pulse.Lib.Array.PtsTo.fst(40,6-41,46)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(40,26-40,27); use=Pulse.Lib.Array.PtsTo.fst(40,26-40,27)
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
         ;; def=Pulse.Lib.Array.PtsTo.fst(41,22-41,24); use=Pulse.Lib.Array.PtsTo.fst(41,22-41,24)
         (=
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x4)
           @x6)
          (FStar.Pervasives.Native.Some
           @u2
           @x3
           (FStar.Seq.Base.index
            @u2
            @x3
            (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x5)
            @x6))))
        :qid refinement_interpretation_Tm_refine_899727538f22ed51609c91f0b4a70cc9.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_899727538f22ed51609c91f0b4a70cc9 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_899727538f22ed51609c91f0b4a70cc9))
  :named refinement_interpretation_Tm_refine_899727538f22ed51609c91f0b4a70cc9))
; haseq for Tm_refine_899727538f22ed51609c91f0b4a70cc9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_899727538f22ed51609c91f0b4a70cc9 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_899727538f22ed51609c91f0b4a70cc9 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_899727538f22ed51609c91f0b4a70cc9))
  :named haseqTm_refine_899727538f22ed51609c91f0b4a70cc9))
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length v == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i) == FStar.Seq.Base.index _s'4 i)))
;   (_fret: Prims.unit)
;   (_s7: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _s7 == FStar.Seq.Base.length v /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s7 ==>
;           FStar.Seq.Base.index _s7 i == FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i)))).
;   FStar.Seq.Base.length _s7 == FStar.Seq.Base.length v /\
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length _s7 ==>
;       FStar.Seq.Base.index _s7 i == FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i))
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): check_return
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): check_assert
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(43,2-43,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.to_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_a24dbacd4bd00cddbf61e734979070b2 a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x8 (Tm_refine_899727538f22ed51609c91f0b4a70cc9 a @x0 @x7 @x3)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
      (and
       ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
       (or
        label_1
        ;; def=Pulse.Lib.Array.PtsTo.fst(35,48-41,47); use=Pulse.Lib.Array.PtsTo.fst(35,48-41,47)
        (=
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x7))
         (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3))))
       ;; def=Pulse.Lib.Array.PtsTo.fst(40,6-41,46); use=Pulse.Lib.Array.PtsTo.fst(40,6-41,46)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 Prims.nat)
           ;; def=Pulse.Lib.Array.PtsTo.fst(40,26-40,27); use=Pulse.Lib.Array.PtsTo.fst(40,26-40,27)
           (<
            (BoxInt_proj_0 @x9)
            (BoxInt_proj_0
             (FStar.Seq.Base.length
              a
              (FStar.Pervasives.Native.option a @x0)
              (FStar.Ghost.reveal
               a
               (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))
               @x7)))))
          ;; def=Pulse.Lib.Array.PtsTo.fst(41,22-41,24); use=Pulse.Lib.Array.PtsTo.fst(41,22-41,24)
          (or
           label_2
           ;; def=Pulse.Lib.Array.PtsTo.fst(41,22-41,24); use=Pulse.Lib.Array.PtsTo.fst(41,22-41,24)
           (=
            (FStar.Seq.Base.index
             a
             (FStar.Pervasives.Native.option a @x0)
             (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x7)
             @x9)
            (FStar.Pervasives.Native.Some
             a
             @x0
             (FStar.Seq.Base.index a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x3) @x9)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.to_mask, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (i: Prims.nat).
;   i < FStar.Seq.Base.length v ==> mask i ==> i < FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fsti(53,11-54,87): check_term_with_expected_type_and_effect
; check_slprop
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 Prims.nat)
       ;; def=Pulse.Lib.Array.PtsTo.fsti(54,36-54,37); use=Pulse.Lib.Array.PtsTo.fsti(54,36-54,37)
       (<
        (BoxInt_proj_0 @x5)
        (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
       ;; def=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61); use=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61)
       (Valid
        ;; def=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61); use=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61)
        (ApplyTT @x4 @x5)))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(54,76-54,81)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(54,76-54,81)
       (<
        (BoxInt_proj_0 @x5)
        (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.0, 2)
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

; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (__: Prims.unit)
;   (v': FStar.Seq.Base.seq t).
;   FStar.Seq.Base.length v' == FStar.Seq.Base.length v ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length v' ==> i < FStar.Seq.Base.length v' /\ i < FStar.Seq.Base.length v)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fsti(55,23-59,48): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Array.PtsTo.fsti(52,0-59,48): post_hint_typing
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Seq.Base.seq a @x0))
       ;; def=Pulse.Lib.Array.PtsTo.fsti(57,24-57,26); use=Pulse.Lib.Array.PtsTo.fsti(57,24-57,26)
       (=
        (FStar.Seq.Base.length a @x0 @x6)
        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27)
          (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x6))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,18-59,42)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,18-59,23)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,18-59,23)
           (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x6))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,33-59,42)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,33-59,42)
           (<
            (BoxInt_proj_0 @x7)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3))))))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.0, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 (Universe Term Term Term) Term)
; typing_Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(54,16-54,87); use=Pulse.Lib.Array.PtsTo.fsti(54,16-54,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 @u0 @x1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8))
  :named typing_Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8))
; interpretation_Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(54,16-54,87); use=Pulse.Lib.Array.PtsTo.fsti(54,16-54,87)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_LessThan
        @x0
        (FStar.Seq.Base.length @u1 (FStar.Pervasives.Native.option @u1 @x2) @x3)))
      (Prims.l_and
       (ApplyTT @x4 @x0)
       (Prims.b2t
        (FStar.Pervasives.Native.uu___is_Some
         @u1
         @x2
         (FStar.Seq.Base.index @u1 (FStar.Pervasives.Native.option @u1 @x2) @x3 @x0))))))
    :pattern ((ApplyTT (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8))
  :named interpretation_Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(54,16-54,87); use=Pulse.Lib.Array.PtsTo.fsti(54,16-54,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall U_zero Prims.nat (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 @u0 @x1 @x2 @x3)))
     ;; def=Pulse.Lib.Array.PtsTo.fsti(54,16-54,87); use=Pulse.Lib.Array.PtsTo.fsti(54,16-54,87)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 Prims.nat)
         ;; def=Pulse.Lib.Array.PtsTo.fsti(54,36-54,37); use=Pulse.Lib.Array.PtsTo.fsti(54,36-54,37)
         (<
          (BoxInt_proj_0 @x4)
          (BoxInt_proj_0 (FStar.Seq.Base.length @u0 (FStar.Pervasives.Native.option @u0 @x1) @x2))))
        ;; def=Pulse.Lib.Array.PtsTo.fsti(54,55-54,86); use=Pulse.Lib.Array.PtsTo.fsti(54,55-54,86)
        (and
         ;; def=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61); use=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61)
         (Valid
          ;; def=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61); use=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61)
          (ApplyTT @x3 @x4))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(54,65-54,86); use=Pulse.Lib.Array.PtsTo.fsti(54,65-54,86)
         (BoxBool_proj_0
          (FStar.Pervasives.Native.uu___is_Some
           @u0
           @x1
           (FStar.Seq.Base.index @u0 (FStar.Pervasives.Native.option @u0 @x1) @x2 @x4)))))
       :qid l_quant_interp_67e2306afc268987b49345c9ccde352c.1)))
    :pattern
     ((Valid
       (Prims.l_Forall U_zero Prims.nat (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_67e2306afc268987b49345c9ccde352c))
  :named l_quant_interp_67e2306afc268987b49345c9ccde352c))








; Encoding query formula : forall (t: Type).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (arr: Pulse.Lib.Array.Core.array t).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (f: PulseCore.FractionalPermission.perm).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (mask: (_: Prims.nat -> Prims.prop)).
;           (forall (i: Prims.nat).
;               i < FStar.Seq.Base.length v ==> mask i ==> i < FStar.Seq.Base.length v) /\
;           (forall (any_result: (_: Prims.nat -> Prims.GTot Prims.prop)).
;               (fun i -> i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)) ==
;               any_result ==>
;               (forall (any_result: Prims.prop).
;                   (forall (i: Prims.nat).
;                       i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)) ==
;                   any_result ==>
;                   (forall (any_result: Pulse.Lib.Core.slprop).
;                       Pulse.Lib.Core.pure (forall (i: Prims.nat).
;                             i < FStar.Seq.Base.length v ==>
;                             mask i /\ Some? (FStar.Seq.Base.index v i)) ==
;                       any_result ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop).
;                           Pulse.Lib.Array.Core.pts_to_mask arr v mask **
;                           Pulse.Lib.Core.pure (forall (i: Prims.nat).
;                                 i < FStar.Seq.Base.length v ==>
;                                 mask i /\ Some? (FStar.Seq.Base.index v i)) ==
;                           any_result ==>
;                           (forall (x: Prims.unit).
;                               (* - Could not prove post-condition *)
;                               forall (v': FStar.Seq.Base.seq t).
;                                 (* - Could not prove post-condition *)
;                                 FStar.Seq.Base.length v' == FStar.Seq.Base.length v ==>
;                                 (forall (i: Prims.nat).
;                                     i < FStar.Seq.Base.length v' ==>
;                                     i < FStar.Seq.Base.length v' /\
;                                     (forall (any_result: Prims.nat).
;                                         i == any_result ==>
;                                         (forall (any_result: t).
;                                             FStar.Seq.Base.index v' i == any_result ==>
;                                             (forall (any_result: FStar.Pervasives.Native.option t).
;                                                 FStar.Pervasives.Native.Some
;                                                 (FStar.Seq.Base.index v' i) ==
;                                                 any_result ==>
;                                                 i < FStar.Seq.Base.length v)))))))))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Array.PtsTo.from_mask’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Array.PtsTo.fsti(52,0-59,48); use=Pulse.Lib.Array.PtsTo.fsti(52,0-59,48)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type a))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(52,28-59,48); use=Pulse.Lib.Array.PtsTo.fsti(52,28-59,48)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
         ;; def=Pulse.Lib.Array.PtsTo.fsti(52,44-59,48); use=Pulse.Lib.Array.PtsTo.fsti(52,44-59,48)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 PulseCore.FractionalPermission.perm)
            ;; def=Pulse.Lib.Array.PtsTo.fsti(52,57-59,48); use=Pulse.Lib.Array.PtsTo.fsti(52,57-59,48)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
               ;; def=Pulse.Lib.Array.PtsTo.fsti(52,57-59,48); use=Pulse.Lib.Array.PtsTo.fsti(52,57-59,48)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                  (and
                   ;; def=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.nat)
                       ;; def=Pulse.Lib.Array.PtsTo.fsti(54,36-54,37); use=Pulse.Lib.Array.PtsTo.fsti(54,36-54,37)
                       (<
                        (BoxInt_proj_0 @x5)
                        (BoxInt_proj_0
                         (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
                       ;; def=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61); use=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61)
                       (Valid
                        ;; def=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61); use=Pulse.Lib.Array.PtsTo.fsti(54,55-54,61)
                        (ApplyTT @x4 @x5)))
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(54,84-54,85)
                      (or
                       label_1
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(54,84-54,85)
                       (<
                        (BoxInt_proj_0 @x5)
                        (BoxInt_proj_0
                         (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))))
                     :qid @query.5))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
                       ;; def=Prims.fst(264,55-264,56); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                       (= (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 a @x0 @x3 @x4) @x5))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 Prims.prop)
                          ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                          (=
                           (Prims.l_Forall
                            U_zero
                            Prims.nat
                            (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 a @x0 @x3 @x4))
                           @x6))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 Pulse.Lib.Core.slprop)
                             ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                             (=
                              (Pulse.Lib.Core.pure
                               (Prims.l_Forall
                                U_zero
                                Prims.nat
                                (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 a @x0 @x3 @x4)))
                              @x7))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 Pulse.Lib.Core.slprop)
                                ;; def=Pulse.Lib.Core.fsti(459,5-459,8); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                                (=
                                 (Pulse.Lib.Core.op_Star_Star
                                  (Pulse.Lib.Array.Core.pts_to_mask a @x0 @x1 @x2 @x3 @x4)
                                  (Pulse.Lib.Core.pure
                                   (Prims.l_Forall
                                    U_zero
                                    Prims.nat
                                    (Tm_abs_8106cbb0980c87ddd5222a6c265ff3e8 a @x0 @x3 @x4))))
                                 @x8))
                               ;; def=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48); use=Pulse.Lib.Array.PtsTo.fsti(53,11-59,48)
                               (forall ((@x9 Term))
                                (! (implies
                                  (HasType @x9 Prims.unit)
                                  ;; def=Pulse.Lib.Array.PtsTo.fsti(55,23-59,48); use=Pulse.Lib.Array.PtsTo.fsti(55,23-59,48)
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (and
                                      (HasType @x10 (FStar.Seq.Base.seq a @x0))
                                      ;; def=Pulse.Lib.Array.PtsTo.fsti(57,24-57,26); use=Pulse.Lib.Array.PtsTo.fsti(57,24-57,26)
                                      (=
                                       (FStar.Seq.Base.length a @x0 @x10)
                                       (FStar.Seq.Base.length
                                        a
                                        (FStar.Pervasives.Native.option a @x0)
                                        @x3)))
                                     ;; def=Pulse.Lib.Array.PtsTo.fsti(57,9-59,48); use=Pulse.Lib.Array.PtsTo.fsti(57,9-59,48)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 Prims.nat)
                                         ;; def=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27); use=Pulse.Lib.Array.PtsTo.fsti(58,26-58,27)
                                         (<
                                          (BoxInt_proj_0 @x11)
                                          (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x10))))
                                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Array.PtsTo.fsti(58,24-59,46)
                                        (and
                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,27-59,28)
                                         (or
                                          label_2
                                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,27-59,28)
                                          (<
                                           (BoxInt_proj_0 @x11)
                                           (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x10))))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(58,24-59,46)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (and
                                             (HasType @x12 Prims.nat)
                                             ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Array.PtsTo.fsti(58,24-59,46)
                                             (= @x11 @x12))
                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(58,24-59,46)
                                            (forall ((@x13 Term))
                                             (! (implies
                                               (and
                                                (HasType @x13 @x0)
                                                ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=Pulse.Lib.Array.PtsTo.fsti(58,24-59,46)
                                                (= (FStar.Seq.Base.index a @x0 @x10 @x11) @x13))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Array.PtsTo.fsti(58,24-59,46)
                                               (forall ((@x14 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x14
                                                    (FStar.Pervasives.Native.option a @x0))
                                                   ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Array.PtsTo.fsti(58,24-59,46)
                                                   (=
                                                    (FStar.Pervasives.Native.Some
                                                     a
                                                     @x0
                                                     (FStar.Seq.Base.index a @x0 @x10 @x11))
                                                    @x14))
                                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,45-59,46)
                                                  (or
                                                   label_3
                                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fsti(59,45-59,46)
                                                   (<
                                                    (BoxInt_proj_0 @x11)
                                                    (BoxInt_proj_0
                                                     (FStar.Seq.Base.length
                                                      a
                                                      (FStar.Pervasives.Native.option a @x0)
                                                      @x3)))))
                                                 :qid @query.15)))
                                              :qid @query.14)))
                                           :qid @query.13))))
                                       :qid @query.12)))
                                    :qid @query.11)))
                                 :qid @query.10)))
                              :qid @query.9)))
                           :qid @query.8)))
                        :qid @query.7)))
                     :qid @query.6))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (i: Prims.nat).
;   i < FStar.Seq.Base.length v ==> mask i ==> i < FStar.Seq.Base.length v
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(47,11-48,87): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 Prims.nat)
       ;; def=Pulse.Lib.Array.PtsTo.fst(48,36-48,37); use=Pulse.Lib.Array.PtsTo.fst(48,36-48,37)
       (<
        (BoxInt_proj_0 @x5)
        (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
       ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
       (Valid
        ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
        (ApplyTT @x4 @x5)))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(48,76-48,81)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(48,76-48,81)
       (<
        (BoxInt_proj_0 @x5)
        (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 2)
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

; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (__: Prims.unit)
;   (v': FStar.Seq.Base.seq t).
;   FStar.Seq.Base.length v' == FStar.Seq.Base.length v ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length v' ==> i < FStar.Seq.Base.length v' /\ i < FStar.Seq.Base.length v)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(49,23-53,48): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Seq.Base.seq a @x0))
       ;; def=Pulse.Lib.Array.PtsTo.fst(51,24-51,26); use=Pulse.Lib.Array.PtsTo.fst(51,24-51,26)
       (=
        (FStar.Seq.Base.length a @x0 @x6)
        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(52,26-52,27); use=Pulse.Lib.Array.PtsTo.fst(52,26-52,27)
          (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x6))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,42)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,23)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,23)
           (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x6))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,33-53,42)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,33-53,42)
           (<
            (BoxInt_proj_0 @x7)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3))))))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_c874794830f366989fcfcbe12da8249e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,36-48,37); use=Pulse.Lib.Array.PtsTo.fst(48,36-48,37)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,86)
         (and
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
          (Valid
           ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
           (ApplyTT @x5 @x6))
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,65-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,65-48,86)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            @u2
            @x3
            (FStar.Seq.Base.index @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4 @x6)))))
        :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
; haseq for Tm_refine_c874794830f366989fcfcbe12da8249e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c874794830f366989fcfcbe12da8249e))
  :named haseqTm_refine_c874794830f366989fcfcbe12da8249e))
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (__:
;   Prims.squash (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)))
;   (i: Prims.nat).
;   i < FStar.Seq.Base.length v ==> mask i
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(55,2-55,31): st
; @Pulse.Lib.Array.PtsTo.fst(55,2-55,31): Tm_ST
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 (Tm_refine_c874794830f366989fcfcbe12da8249e a @x0 @x3 @x4))
       (HasType @x6 Prims.nat)
       ;; def=Pulse.Lib.Array.Core.fsti(98,36-98,37); use=Pulse.Lib.Array.PtsTo.fst(55,2-55,11)
       (<
        (BoxInt_proj_0 @x6)
        (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3))))
      ;; def=Pulse.Lib.Array.Core.fsti(98,56-98,62); use=Pulse.Lib.Array.PtsTo.fst(55,2-55,11)
      (or
       label_1
       ;; def=Pulse.Lib.Array.Core.fsti(98,56-98,62); use=Pulse.Lib.Array.PtsTo.fst(55,2-55,11)
       (Valid
        ;; def=Pulse.Lib.Array.Core.fsti(98,56-98,62); use=Pulse.Lib.Array.PtsTo.fst(55,2-55,11)
        (ApplyTT @x4 @x6))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_c874794830f366989fcfcbe12da8249e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,36-48,37); use=Pulse.Lib.Array.PtsTo.fst(48,36-48,37)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,86)
         (and
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
          (Valid
           ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
           (ApplyTT @x5 @x6))
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,65-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,65-48,86)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            @u2
            @x3
            (FStar.Seq.Base.index @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4 @x6)))))
        :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
; haseq for Tm_refine_c874794830f366989fcfcbe12da8249e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c874794830f366989fcfcbe12da8249e))
  :named haseqTm_refine_c874794830f366989fcfcbe12da8249e))
(declare-fun Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named refinement_kinding_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(44,79-44,86); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named refinement_interpretation_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
; haseq for Tm_refine_8bfb0f62f3cc7b590f841fd88274d588
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2))))
    :qid haseqTm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named haseqTm_refine_8bfb0f62f3cc7b590f841fd88274d588))
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (__:
;   Prims.squash (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)))
;   (__: Prims.unit)
;   (i: Prims.nat{i < FStar.Seq.Base.length v}).
;   Some? (FStar.Seq.Base.index v i)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(56,7-56,13): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_assert
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 (Tm_refine_c874794830f366989fcfcbe12da8249e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 a @x0 @x3)))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Array.PtsTo.fst(56,71-56,72)
      (or
       label_1
       ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Array.PtsTo.fst(56,71-56,72)
       (BoxBool_proj_0
        (FStar.Pervasives.Native.uu___is_Some
         a
         @x0
         (FStar.Seq.Base.index a (FStar.Pervasives.Native.option a @x0) @x3 @x7)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.Native.__proj__Some__item__v (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.init_ghost (Universe Term Term Term) Term)
; i: Prims.nat{i < len} -> Prims.GTot a
(declare-fun Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 (Term Term Universe) Term)
(declare-fun Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb (Universe Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; interpretation_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102
;;; Fact-ids: Name FStar.Seq.Base.init_aux_ghost; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(41,29-41,92); use=FStar.Seq.Base.fsti(41,75-41,102)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x1 @x2 @u3))
     ;; def=FStar.Seq.Base.fsti(41,29-41,92); use=FStar.Seq.Base.fsti(41,75-41,102)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
        (HasType (ApplyTT @x0 @x4) @x2))
       :pattern ((ApplyTT @x0 @x4))
       :qid FStar.Seq.Base_interpretation_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x1 @x2 @u3)))
    :qid FStar.Seq.Base_interpretation_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
  :named FStar.Seq.Base_interpretation_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
; haseq for Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1))))
    :qid haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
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
; kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102
;;; Fact-ids: Name FStar.Seq.Base.init_aux_ghost; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(41,29-41,92); use=FStar.Seq.Base.fsti(41,75-41,102)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
  :named kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
; Lemma: FStar.Seq.Base.init_ghost_index_
;;; Fact-ids: Name FStar.Seq.Base.init_ghost_index_; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x2 @x1 @u0))
      (HasType @x4 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(227,20-227,27); use=FStar.Seq.Base.fsti(227,20-227,27)
      (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x2)))
     ;; def=FStar.Seq.Base.fsti(228,13-228,62); use=FStar.Seq.Base.fsti(228,13-228,62)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3) @x4)
      (ApplyTT @x3 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.init_ghost_index_))
  :named lemma_FStar.Seq.Base.init_ghost_index_))
; Lemma: FStar.Seq.Base.lemma_init_ghost_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_init_ghost_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x2 @x1 @u0)))
     ;; def=FStar.Seq.Base.fsti(109,11-109,47); use=FStar.Seq.Base.fsti(109,11-109,47)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_init_ghost_len))
  :named lemma_FStar.Seq.Base.lemma_init_ghost_len))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2)
     (FStar.Pervasives.Native.Some_@v @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid proj_equation_FStar.Pervasives.Native.Some_@v))
  :named proj_equation_FStar.Pervasives.Native.Some_@v))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option @u2 @x3))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
      (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (HasType (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.__proj__Some__item__v))
  :named typing_FStar.Pervasives.Native.__proj__Some__item__v))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.init_ghost; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,26-44,36); use=FStar.Seq.Base.fsti(44,26-44,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x2 @x1 @u0)))
     (HasType (FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.init_ghost @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.init_ghost))
  :named typing_FStar.Seq.Base.init_ghost))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_c874794830f366989fcfcbe12da8249e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,36-48,37); use=Pulse.Lib.Array.PtsTo.fst(48,36-48,37)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,86)
         (and
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
          (Valid
           ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
           (ApplyTT @x5 @x6))
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,65-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,65-48,86)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            @u2
            @x3
            (FStar.Seq.Base.index @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4 @x6)))))
        :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
; haseq for Tm_refine_c874794830f366989fcfcbe12da8249e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c874794830f366989fcfcbe12da8249e))
  :named haseqTm_refine_c874794830f366989fcfcbe12da8249e))
(declare-fun Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(50,8-53,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named refinement_kinding_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(50,8-53,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(44,79-44,86); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named refinement_interpretation_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
; haseq for Tm_refine_8bfb0f62f3cc7b590f841fd88274d588
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(50,8-53,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2))))
    :qid haseqTm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named haseqTm_refine_8bfb0f62f3cc7b590f841fd88274d588))

; i: nat{i < Seq.length v} -> Prims.GTot t
(declare-fun Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e (Universe Term Term) Term)
; kinding_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
  :named kinding_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u2 @x3 @x4)))
    :qid Pulse.Lib.Array.PtsTo_pre_typing_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
  :named Pulse.Lib.Array.PtsTo_pre_typing_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
; interpretation_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u1 @x2 @x3))
     ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u1 @x2 @x3))
        (HasType (ApplyTT @x0 @x4) @x2))
       :pattern ((ApplyTT @x0 @x4))
       :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u1 @x2 @x3)))
    :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
  :named Pulse.Lib.Array.PtsTo_interpretation_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
(declare-fun Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 (Universe Term Term) Term)
; typing_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(56,65-56,88); use=Pulse.Lib.Array.PtsTo.fst(50,8-53,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 @u0 @x1 @x2)
     (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u0 @x1 @x2))
    :pattern ((Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 @u0 @x1 @x2))
    :qid typing_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423))
  :named typing_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423))
; interpretation_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(56,65-56,88); use=Pulse.Lib.Array.PtsTo.fst(50,8-53,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 @u1 @x2 @x3) @x0)
     (FStar.Pervasives.Native.__proj__Some__item__v
      @u1
      @x2
      (FStar.Seq.Base.index @u1 (FStar.Pervasives.Native.option @u1 @x2) @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423))
  :named interpretation_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423))








; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (__:
;   Prims.squash (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)))
;   (__: Prims.unit).
;   FStar.Seq.Base.length (FStar.Seq.Base.init_ghost (FStar.Seq.Base.length v)
;         (fun i -> (FStar.Seq.Base.index v i).v)) ==
;   FStar.Seq.Base.length v /\
;   (forall (i: Prims.nat).
;       i <
;       FStar.Seq.Base.length (FStar.Seq.Base.init_ghost (FStar.Seq.Base.length v)
;             (fun i -> (FStar.Seq.Base.index v i).v)) ==>
;       FStar.Pervasives.Native.Some
;       (FStar.Seq.Base.index (FStar.Seq.Base.init_ghost (FStar.Seq.Base.length v)
;               (fun i -> (FStar.Seq.Base.index v i).v))
;           i) ==
;       FStar.Seq.Base.index v i)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_return
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_assert
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 (Tm_refine_c874794830f366989fcfcbe12da8249e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
      (and
       ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
       (or
        label_1
        ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
        (=
         (FStar.Seq.Base.length
          a
          @x0
          (FStar.Seq.Base.init_ghost
           a
           @x0
           (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)
           (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 a @x0 @x3)))
         (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
       ;; def=Pulse.Lib.Array.PtsTo.fst(52,6-53,47); use=Pulse.Lib.Array.PtsTo.fst(52,6-53,47)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.nat)
           ;; def=Pulse.Lib.Array.PtsTo.fst(52,26-52,27); use=Pulse.Lib.Array.PtsTo.fst(52,26-52,27)
           (<
            (BoxInt_proj_0 @x7)
            (BoxInt_proj_0
             (FStar.Seq.Base.length
              a
              @x0
              (FStar.Seq.Base.init_ghost
               a
               @x0
               (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)
               (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 a @x0 @x3))))))
          ;; def=Pulse.Lib.Array.PtsTo.fst(53,30-53,32); use=Pulse.Lib.Array.PtsTo.fst(53,30-53,32)
          (or
           label_2
           ;; def=Pulse.Lib.Array.PtsTo.fst(53,30-53,32); use=Pulse.Lib.Array.PtsTo.fst(53,30-53,32)
           (=
            (FStar.Pervasives.Native.Some
             a
             @x0
             (FStar.Seq.Base.index
              a
              @x0
              (FStar.Seq.Base.init_ghost
               a
               @x0
               (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)
               (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 a @x0 @x3))
              @x7))
            (FStar.Seq.Base.index a (FStar.Pervasives.Native.option a @x0) @x3 @x7))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 6)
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

(declare-fun Tm_refine_c874794830f366989fcfcbe12da8249e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,36-48,37); use=Pulse.Lib.Array.PtsTo.fst(48,36-48,37)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,86)
         (and
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
          (Valid
           ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
           (ApplyTT @x5 @x6))
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,65-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,65-48,86)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            @u2
            @x3
            (FStar.Seq.Base.index @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4 @x6)))))
        :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
; haseq for Tm_refine_c874794830f366989fcfcbe12da8249e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c874794830f366989fcfcbe12da8249e))
  :named haseqTm_refine_c874794830f366989fcfcbe12da8249e))
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (__:
;   Prims.squash (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (v': FStar.Seq.Base.seq t).
;   FStar.Seq.Base.length v' == FStar.Seq.Base.length v ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length v' ==> i < FStar.Seq.Base.length v' /\ i < FStar.Seq.Base.length v)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_return
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_assert
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 (Tm_refine_c874794830f366989fcfcbe12da8249e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq a @x0))
       ;; def=Pulse.Lib.Array.PtsTo.fst(51,24-51,26); use=Pulse.Lib.Array.PtsTo.fst(51,24-51,26)
       (=
        (FStar.Seq.Base.length a @x0 @x8)
        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType @x9 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(52,26-52,27); use=Pulse.Lib.Array.PtsTo.fst(52,26-52,27)
          (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x8))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,42)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,23)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,23)
           (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x8))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,33-53,42)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,33-53,42)
           (<
            (BoxInt_proj_0 @x9)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3))))))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 7)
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

(declare-fun Tm_refine_c874794830f366989fcfcbe12da8249e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,36-48,37); use=Pulse.Lib.Array.PtsTo.fst(48,36-48,37)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,86)
         (and
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
          (Valid
           ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
           (ApplyTT @x5 @x6))
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,65-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,65-48,86)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            @u2
            @x3
            (FStar.Seq.Base.index @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4 @x6)))))
        :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
; haseq for Tm_refine_c874794830f366989fcfcbe12da8249e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c874794830f366989fcfcbe12da8249e))
  :named haseqTm_refine_c874794830f366989fcfcbe12da8249e))
; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (__:
;   Prims.squash (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (v': FStar.Seq.Base.seq t).
;   FStar.Seq.Base.length v' == FStar.Seq.Base.length v ==>
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length v' ==> i < FStar.Seq.Base.length v' /\ i < FStar.Seq.Base.length v)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_return
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_assert
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 (Tm_refine_c874794830f366989fcfcbe12da8249e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Seq.Base.seq a @x0))
       ;; def=Pulse.Lib.Array.PtsTo.fst(51,24-51,26); use=Pulse.Lib.Array.PtsTo.fst(51,24-51,26)
       (=
        (FStar.Seq.Base.length a @x0 @x8)
        (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType @x9 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(52,26-52,27); use=Pulse.Lib.Array.PtsTo.fst(52,26-52,27)
          (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x8))))
         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,42)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,23)
          (or
           label_1
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,18-53,23)
           (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 (FStar.Seq.Base.length a @x0 @x8))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,33-53,42)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Array.PtsTo.fst(53,33-53,42)
           (<
            (BoxInt_proj_0 @x9)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3))))))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 8)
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

(declare-fun Tm_refine_c874794830f366989fcfcbe12da8249e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,36-48,37); use=Pulse.Lib.Array.PtsTo.fst(48,36-48,37)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,86)
         (and
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
          (Valid
           ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
           (ApplyTT @x5 @x6))
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,65-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,65-48,86)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            @u2
            @x3
            (FStar.Seq.Base.index @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4 @x6)))))
        :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
; haseq for Tm_refine_c874794830f366989fcfcbe12da8249e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c874794830f366989fcfcbe12da8249e))
  :named haseqTm_refine_c874794830f366989fcfcbe12da8249e))
(declare-fun Tm_refine_15170d6b1e0047b3b827e9bc2d995912 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_15170d6b1e0047b3b827e9bc2d995912 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_15170d6b1e0047b3b827e9bc2d995912 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_15170d6b1e0047b3b827e9bc2d995912))
  :named refinement_kinding_Tm_refine_15170d6b1e0047b3b827e9bc2d995912))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_15170d6b1e0047b3b827e9bc2d995912 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
      (=
       (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4))
       (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x5))
      ;; def=Pulse.Lib.Array.PtsTo.fst(52,6-53,47); use=Pulse.Lib.Array.PtsTo.fst(52,6-53,47)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(52,26-52,27); use=Pulse.Lib.Array.PtsTo.fst(52,26-52,27)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length @u2 @x3 (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(53,30-53,32); use=Pulse.Lib.Array.PtsTo.fst(53,30-53,32)
         (=
          (FStar.Pervasives.Native.Some
           @u2
           @x3
           (FStar.Seq.Base.index
            @u2
            @x3
            (FStar.Ghost.reveal @u2 (FStar.Seq.Base.seq @u2 @x3) @x4)
            @x6))
          (FStar.Seq.Base.index @u2 (FStar.Pervasives.Native.option @u2 @x3) @x5 @x6)))
        :qid refinement_interpretation_Tm_refine_15170d6b1e0047b3b827e9bc2d995912.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_15170d6b1e0047b3b827e9bc2d995912 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_15170d6b1e0047b3b827e9bc2d995912))
  :named refinement_interpretation_Tm_refine_15170d6b1e0047b3b827e9bc2d995912))
; haseq for Tm_refine_15170d6b1e0047b3b827e9bc2d995912
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_15170d6b1e0047b3b827e9bc2d995912 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_15170d6b1e0047b3b827e9bc2d995912 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_15170d6b1e0047b3b827e9bc2d995912))
  :named haseqTm_refine_15170d6b1e0047b3b827e9bc2d995912))
; Encoding query formula : forall (t: Type) (arr: Pulse.Lib.Array.Core.array t) (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t)) (mask: (_: Prims.nat -> Prims.prop))
;   (__:
;   Prims.squash (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)))
;   (__: Prims.unit) (__: Prims.unit) (_v'8: FStar.Ghost.erased (FStar.Seq.Base.seq t))
;   (__:
;   Prims.squash (FStar.Seq.Base.length _v'8 == FStar.Seq.Base.length v /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _v'8 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index _v'8 i) == FStar.Seq.Base.index v i))).
;   FStar.Seq.Base.length _v'8 == FStar.Seq.Base.length v /\
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length _v'8 ==>
;       FStar.Pervasives.Native.Some (FStar.Seq.Base.index _v'8 i) == FStar.Seq.Base.index v i)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_return
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_assert
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 (Tm_refine_c874794830f366989fcfcbe12da8249e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased a (FStar.Seq.Base.seq a @x0)))
       (HasType @x9 (Tm_refine_15170d6b1e0047b3b827e9bc2d995912 a @x0 @x8 @x3)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
      (and
       ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
       (or
        label_1
        ;; def=Pulse.Lib.Array.PtsTo.fst(46,50-53,48); use=Pulse.Lib.Array.PtsTo.fst(46,50-53,48)
        (=
         (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8))
         (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
       ;; def=Pulse.Lib.Array.PtsTo.fst(52,6-53,47); use=Pulse.Lib.Array.PtsTo.fst(52,6-53,47)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType @x10 Prims.nat)
           ;; def=Pulse.Lib.Array.PtsTo.fst(52,26-52,27); use=Pulse.Lib.Array.PtsTo.fst(52,26-52,27)
           (<
            (BoxInt_proj_0 @x10)
            (BoxInt_proj_0
             (FStar.Seq.Base.length a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8)))))
          ;; def=Pulse.Lib.Array.PtsTo.fst(53,30-53,32); use=Pulse.Lib.Array.PtsTo.fst(53,30-53,32)
          (or
           label_2
           ;; def=Pulse.Lib.Array.PtsTo.fst(53,30-53,32); use=Pulse.Lib.Array.PtsTo.fst(53,30-53,32)
           (=
            (FStar.Pervasives.Native.Some
             a
             @x0
             (FStar.Seq.Base.index a @x0 (FStar.Ghost.reveal a (FStar.Seq.Base.seq a @x0) @x8) @x10))
            (FStar.Seq.Base.index a (FStar.Pervasives.Native.option a @x0) @x3 @x10))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 9)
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

(declare-fun Tm_refine_c874794830f366989fcfcbe12da8249e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_kinding_Tm_refine_c874794830f366989fcfcbe12da8249e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,36-48,37); use=Pulse.Lib.Array.PtsTo.fst(48,36-48,37)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,86)
         (and
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
          (Valid
           ;; def=Pulse.Lib.Array.PtsTo.fst(48,55-48,61); use=Pulse.Lib.Array.PtsTo.fst(48,55-48,61)
           (ApplyTT @x5 @x6))
          ;; def=Pulse.Lib.Array.PtsTo.fst(48,65-48,86); use=Pulse.Lib.Array.PtsTo.fst(48,65-48,86)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            @u2
            @x3
            (FStar.Seq.Base.index @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4 @x6)))))
        :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c874794830f366989fcfcbe12da8249e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
  :named refinement_interpretation_Tm_refine_c874794830f366989fcfcbe12da8249e))
; haseq for Tm_refine_c874794830f366989fcfcbe12da8249e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(48,16-48,87); use=Pulse.Lib.Array.PtsTo.fst(48,16-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c874794830f366989fcfcbe12da8249e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c874794830f366989fcfcbe12da8249e))
  :named haseqTm_refine_c874794830f366989fcfcbe12da8249e))
(declare-fun Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named refinement_kinding_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(44,79-44,86); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 (FStar.Pervasives.Native.option @u2 @x3) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named refinement_interpretation_Tm_refine_8bfb0f62f3cc7b590f841fd88274d588))
; haseq for Tm_refine_8bfb0f62f3cc7b590f841fd88274d588
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(56,29-56,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u0 @x1 @x2))))
    :qid haseqTm_refine_8bfb0f62f3cc7b590f841fd88274d588))
  :named haseqTm_refine_8bfb0f62f3cc7b590f841fd88274d588))

; i: nat{i < Seq.length v} -> Prims.GTot t
(declare-fun Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e (Universe Term Term) Term)
; kinding_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(46,50-56,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
  :named kinding_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(46,50-56,39)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u2 @x3 @x4)))
    :qid Pulse.Lib.Array.PtsTo_pre_typing_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
  :named Pulse.Lib.Array.PtsTo_pre_typing_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
; interpretation_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(46,50-56,39)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u1 @x2 @x3))
     ;; def=FStar.Seq.Base.fsti(44,71-44,88); use=Pulse.Lib.Array.PtsTo.fst(46,50-56,39)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 (Tm_refine_8bfb0f62f3cc7b590f841fd88274d588 @u1 @x2 @x3))
        (HasType (ApplyTT @x0 @x4) @x2))
       :pattern ((ApplyTT @x0 @x4))
       :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u1 @x2 @x3)))
    :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
  :named Pulse.Lib.Array.PtsTo_interpretation_Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e))
(declare-fun Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 (Universe Term Term) Term)
; typing_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(56,65-56,88); use=Pulse.Lib.Array.PtsTo.fst(56,65-56,88)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 @u0 @x1 @x2)
     (Tm_ghost_arrow_5b3d0582fa9d886b9ed83786f9b37a8e @u0 @x1 @x2))
    :pattern ((Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 @u0 @x1 @x2))
    :qid typing_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423))
  :named typing_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423))
; interpretation_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(56,65-56,88); use=Pulse.Lib.Array.PtsTo.fst(56,65-56,88)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 @u1 @x2 @x3) @x0)
     (FStar.Pervasives.Native.__proj__Some__item__v
      @u1
      @x2
      (FStar.Seq.Base.index @u1 (FStar.Pervasives.Native.option @u1 @x2) @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423))
  :named interpretation_Tm_abs_96a9ea5868f27b1d9c87fa10618c8423))




; Encoding query formula : forall (t: Type)
;   (arr: Pulse.Lib.Array.Core.array t)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: FStar.Seq.Base.seq (FStar.Pervasives.Native.option t))
;   (mask: (_: Prims.nat -> Prims.prop))
;   (__:
;   Prims.squash (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length v ==> mask i /\ Some? (FStar.Seq.Base.index v i)))
;   (__: Prims.unit).
;   FStar.Seq.Base.length (FStar.Seq.Base.init_ghost (FStar.Seq.Base.length v)
;         (fun i -> (FStar.Seq.Base.index v i).v)) ==
;   FStar.Seq.Base.length v /\
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length v ==>
;       FStar.Pervasives.Native.Some
;       (FStar.Seq.Base.index (FStar.Seq.Base.init_ghost (FStar.Seq.Base.length v)
;               (fun i -> (FStar.Seq.Base.index v i).v))
;           i) ==
;       FStar.Seq.Base.index v i)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): check_assert
; @Pulse.Lib.Array.PtsTo.fst(56,2-56,90): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): check_bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(55,2-56,91): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.from_mask] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)))
       (HasType @x4 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
       (HasType @x5 (Tm_refine_c874794830f366989fcfcbe12da8249e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-56,88); use=Pulse.Lib.Array.PtsTo.fst(29,24-56,88)
      (and
       ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-56,88); use=Pulse.Lib.Array.PtsTo.fst(29,24-56,88)
       (or
        label_1
        ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-56,88); use=Pulse.Lib.Array.PtsTo.fst(29,24-56,88)
        (=
         (FStar.Seq.Base.length
          a
          @x0
          (FStar.Seq.Base.init_ghost
           a
           @x0
           (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)
           (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 a @x0 @x3)))
         (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)))
       ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.nat)
           ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
           (<
            (BoxInt_proj_0 @x7)
            (BoxInt_proj_0 (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3))))
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
          (or
           label_2
           ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
           (=
            (FStar.Pervasives.Native.Some
             a
             @x0
             (FStar.Seq.Base.index
              a
              @x0
              (FStar.Seq.Base.init_ghost
               a
               @x0
               (FStar.Seq.Base.length a (FStar.Pervasives.Native.option a @x0) @x3)
               (Tm_abs_96a9ea5868f27b1d9c87fa10618c8423 a @x0 @x3))
              @x7))
            (FStar.Seq.Base.index a (FStar.Pervasives.Native.option a @x0) @x3 @x7))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.from_mask, 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Array.PtsTo.pts_to (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Array.PtsTo.pts_to@tok (Universe) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
; [@@@ mkey]x: array a -> s: Seq.seq a -> slprop
(declare-fun Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde (Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_1780a0fddfda88c43d203b562c6d3f5b () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.has_pts_to_array; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_0ef742523d266d8643d3ba39c85f51e5))
  :named @kick_partial_app_0ef742523d266d8643d3ba39c85f51e5))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.has_pts_to_larray; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Array.PtsTo.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_60b96a57ecfbe3ff869c002fc7403507))
  :named @kick_partial_app_60b96a57ecfbe3ff869c002fc7403507))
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
; interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u1))
     (and
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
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
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.2))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Array.Core.array @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde.3))
      ;; def=Pulse.Lib.Array.PtsTo.fsti(31,15-31,95); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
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
; Equation for Pulse.Lib.Array.PtsTo.pts_to
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(28,4-28,10); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.Core.op_exists_Star
      @u0
      (FStar.Seq.Base.seq @u0 (FStar.Pervasives.Native.option @u0 @x1))
      (Tm_abs_dee827422684542230a0ca1e11945ebc @u0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Pulse.Lib.Array.PtsTo.pts_to))
  :named defn_equation_Pulse.Lib.Array.PtsTo.pts_to))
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
; Equation for Pulse.Lib.Array.PtsTo.pts_to
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(28,4-28,10); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.Array.PtsTo.fst(29,2-31,84); use=Pulse.Lib.Array.PtsTo.fst(29,2-31,84)
     (Valid
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,2-31,84); use=Pulse.Lib.Array.PtsTo.fst(29,2-31,84)
      (Pulse.Lib.Core.op_exists_Star
       @u0
       (FStar.Seq.Base.seq @u0 (FStar.Pervasives.Native.option @u0 @x1))
       (Tm_abs_dee827422684542230a0ca1e11945ebc @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.Array.PtsTo.pts_to))
  :named equation_Pulse.Lib.Array.PtsTo.pts_to))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(28,4-28,10); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Array.PtsTo.pts_to@tok @u0)
     (Tm_arrow_6925b575cf18606e23a4e8d9e70a3dde @u0))
    :pattern ((Pulse.Lib.Array.PtsTo.pts_to@tok @u0))
    :qid function_token_typing_Pulse.Lib.Array.PtsTo.pts_to))
  :named function_token_typing_Pulse.Lib.Array.PtsTo.pts_to))
; haseq for Tm_refine_1780a0fddfda88c43d203b562c6d3f5b
;;; Fact-ids: Name FStar.Seq.Properties.createL_post; Namespace FStar.Seq.Properties
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_1780a0fddfda88c43d203b562c6d3f5b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_1780a0fddfda88c43d203b562c6d3f5b))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Prims.op_GreaterThanOrEqual @x0 @x1)
     (BoxBool (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_GreaterThanOrEqual))
  :named primitive_Prims.op_GreaterThanOrEqual))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.createL_post; Namespace FStar.Seq.Properties
(assert
 (! ;; def=Prims.fst(642,11-642,25); use=Prims.fst(642,11-642,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_1780a0fddfda88c43d203b562c6d3f5b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(165,27-165,38); use=Prims.fst(165,27-165,38)
      (= (Prims.op_GreaterThanOrEqual @x1 (BoxInt 0)) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_1780a0fddfda88c43d203b562c6d3f5b))
    :qid refinement_interpretation_Tm_refine_1780a0fddfda88c43d203b562c6d3f5b))
  :named refinement_interpretation_Tm_refine_1780a0fddfda88c43d203b562c6d3f5b))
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
;;; Fact-ids: Name FStar.Seq.Properties.createL_post; Namespace FStar.Seq.Properties
(assert
 (! (HasType Tm_refine_1780a0fddfda88c43d203b562c6d3f5b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_1780a0fddfda88c43d203b562c6d3f5b))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(28,4-28,10); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Array.PtsTo.fst(28,4-28,10); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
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
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid typing_Prims.op_GreaterThanOrEqual))
  :named typing_Prims.op_GreaterThanOrEqual))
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
;;; Fact-ids: Name Pulse.Lib.Array.PtsTo.pts_to; Namespace Pulse.Lib.Array.PtsTo
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(28,4-28,10); use=Pulse.Lib.Array.PtsTo.fst(28,4-28,10)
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; i: int{i >= 0 == true <: prop} -> prop
(declare-fun Tm_arrow_a20537b310ec375dd953bb978c850dbd () Term)
; kinding_Tm_arrow_a20537b310ec375dd953bb978c850dbd
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_a20537b310ec375dd953bb978c850dbd (Tm_type U_zero))
  :named kinding_Tm_arrow_a20537b310ec375dd953bb978c850dbd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-642,25); use=Prims.fst(642,11-642,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_a20537b310ec375dd953bb978c850dbd)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_a20537b310ec375dd953bb978c850dbd))
    :qid Pulse.Lib.Array.PtsTo_pre_typing_Tm_arrow_a20537b310ec375dd953bb978c850dbd))
  :named Pulse.Lib.Array.PtsTo_pre_typing_Tm_arrow_a20537b310ec375dd953bb978c850dbd))
; interpretation_Tm_arrow_a20537b310ec375dd953bb978c850dbd
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-642,25); use=Prims.fst(642,11-642,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a20537b310ec375dd953bb978c850dbd)
     (and
      ;; def=Prims.fst(642,11-642,25); use=Prims.fst(642,11-642,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_refine_1780a0fddfda88c43d203b562c6d3f5b)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_a20537b310ec375dd953bb978c850dbd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_a20537b310ec375dd953bb978c850dbd))
    :qid Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_a20537b310ec375dd953bb978c850dbd))
  :named Pulse.Lib.Array.PtsTo_interpretation_Tm_arrow_a20537b310ec375dd953bb978c850dbd))
(declare-fun Tm_abs_0240be7cfe4161da6846c90a312d7b19 () Term)
; typing_Tm_abs_0240be7cfe4161da6846c90a312d7b19
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_0240be7cfe4161da6846c90a312d7b19 Tm_arrow_a20537b310ec375dd953bb978c850dbd)
  :named typing_Tm_abs_0240be7cfe4161da6846c90a312d7b19))
; interpretation_Tm_abs_0240be7cfe4161da6846c90a312d7b19
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,68-29,72); use=Pulse.Lib.Array.PtsTo.fst(29,68-29,72)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_0240be7cfe4161da6846c90a312d7b19 @x0) Prims.l_True)
    :pattern ((ApplyTT Tm_abs_0240be7cfe4161da6846c90a312d7b19 @x0))
    :qid interpretation_Tm_abs_0240be7cfe4161da6846c90a312d7b19))
  :named interpretation_Tm_abs_0240be7cfe4161da6846c90a312d7b19))





(declare-fun Tm_abs_8642bc9697cbaf6112b1deb89ebb109b (Universe Term Term Term) Term)
; typing_Tm_abs_8642bc9697cbaf6112b1deb89ebb109b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_8642bc9697cbaf6112b1deb89ebb109b @u0 @x1 @x2 @x3)
     Tm_arrow_a20537b310ec375dd953bb978c850dbd)
    :pattern ((Tm_abs_8642bc9697cbaf6112b1deb89ebb109b @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_8642bc9697cbaf6112b1deb89ebb109b))
  :named typing_Tm_abs_8642bc9697cbaf6112b1deb89ebb109b))
; interpretation_Tm_abs_8642bc9697cbaf6112b1deb89ebb109b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_8642bc9697cbaf6112b1deb89ebb109b @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.eq2
       U_zero
       Prims.bool
       (Prims.op_LessThan
        @x0
        (FStar.Seq.Base.length @u1 (FStar.Pervasives.Native.option @u1 @x2) @x3))
       (BoxBool true))
      (Prims.eq2
       @u1
       (FStar.Pervasives.Native.option @u1 @x2)
       (FStar.Pervasives.Native.Some @u1 @x2 (FStar.Seq.Base.index @u1 @x2 @x4 @x0))
       (FStar.Seq.Base.index @u1 (FStar.Pervasives.Native.option @u1 @x2) @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_8642bc9697cbaf6112b1deb89ebb109b @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_8642bc9697cbaf6112b1deb89ebb109b))
  :named interpretation_Tm_abs_8642bc9697cbaf6112b1deb89ebb109b))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       Tm_refine_1780a0fddfda88c43d203b562c6d3f5b
       (Tm_abs_8642bc9697cbaf6112b1deb89ebb109b @u0 @x1 @x2 @x3)))
     ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 Tm_refine_1780a0fddfda88c43d203b562c6d3f5b)
         ;; def=Prims.fst(165,27-165,38); use=Prims.fst(165,27-165,38)
         (=
          (Prims.op_LessThan
           @x4
           (FStar.Seq.Base.length @u0 (FStar.Pervasives.Native.option @u0 @x1) @x2))
          (BoxBool true)))
        ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
        (=
         (FStar.Pervasives.Native.Some @u0 @x1 (FStar.Seq.Base.index @u0 @x1 @x3 @x4))
         (FStar.Seq.Base.index @u0 (FStar.Pervasives.Native.option @u0 @x1) @x2 @x4)))
       :qid l_quant_interp_613a137710b2d5654c5efe3b041ae3f2.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        Tm_refine_1780a0fddfda88c43d203b562c6d3f5b
        (Tm_abs_8642bc9697cbaf6112b1deb89ebb109b @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_613a137710b2d5654c5efe3b041ae3f2))
  :named l_quant_interp_613a137710b2d5654c5efe3b041ae3f2))

(declare-fun Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4 (Universe Term Term Term Term) Term)
; typing_Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-31,84); use=Pulse.Lib.Array.PtsTo.fst(29,38-31,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_cbf2673442f6f39e5f8853dc54494acf @u0 @x1))
    :pattern ((Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4))
  :named typing_Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4))
; interpretation_Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-31,84); use=Pulse.Lib.Array.PtsTo.fst(29,38-31,84)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4 @u1 @x2 @x3 @x4 @x5) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Array.Core.pts_to_mask @u1 @x2 @x3 @x4 @x0 Tm_abs_0240be7cfe4161da6846c90a312d7b19)
      (Pulse.Lib.Core.pure
       (Prims.l_and
        (Prims.eq2
         U_zero
         Tm_refine_1780a0fddfda88c43d203b562c6d3f5b
         (FStar.Seq.Base.length @u1 @x2 @x5)
         (FStar.Seq.Base.length @u1 (FStar.Pervasives.Native.option @u1 @x2) @x0))
        (Prims.l_Forall
         U_zero
         Tm_refine_1780a0fddfda88c43d203b562c6d3f5b
         (Tm_abs_8642bc9697cbaf6112b1deb89ebb109b @u1 @x2 @x0 @x5))))))
    :pattern ((ApplyTT (Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4))
  :named interpretation_Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4))
; Encoding query formula : forall (a: Type)
;   (x: Pulse.Lib.Array.Core.array a)
;   (p: PulseCore.FractionalPermission.perm)
;   (s: FStar.Seq.Base.seq a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Array.PtsTo.pts_to x s) ==> p pure_result) ==>
;     Pulse.Lib.Core.timeless (exists* (s': FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)).
;           Pulse.Lib.Array.Core.pts_to_mask x s' (fun _ -> Prims.l_True) **
;           Pulse.Lib.Core.pure (FStar.Seq.Base.length s == FStar.Seq.Base.length s' /\
;               (forall (i: Prims.int{i >= 0 == true <: Prims.prop}).
;                   i < FStar.Seq.Base.length s' == true ==>
;                   FStar.Pervasives.Native.Some (FStar.Seq.Base.index s i) ==
;                   FStar.Seq.Base.index s' i))) /\
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Array.PtsTo.pts_to x s) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to_timeless’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
              (or
               label_2
               ;; def=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
               (Valid
                ;; def=Pulse.Lib.Array.PtsTo.fsti(62,10-62,36); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Array.PtsTo.pts_to a @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
         (and
          ;; def=Pulse.Lib.Array.PtsTo.fst(60,14-60,40); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,13)
          (or
           label_3
           ;; def=Pulse.Lib.Array.PtsTo.fst(60,14-60,40); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,13)
           (Valid
            ;; def=Pulse.Lib.Array.PtsTo.fst(60,14-60,40); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,13)
            (Pulse.Lib.Core.timeless
             (Pulse.Lib.Core.op_exists_Star
              a
              (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))
              (Tm_abs_2a49d3d04d0e2eda70b0e61d5819a5a4 a @x0 @x1 @x2 @x3)))))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=Pulse.Lib.Array.PtsTo.fst(60,14-60,40); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,13)
              (Valid
               ;; def=Pulse.Lib.Array.PtsTo.fst(60,14-60,40); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,13)
               (Pulse.Lib.Core.timeless (Pulse.Lib.Array.PtsTo.pts_to a @x0 @x1 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Array.PtsTo.fst(60,2-60,40)
              (ApplyTT @x4 @x5)))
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.pts_to_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.SizeT.fits (Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Pulse.Lib.Array.Core.length (Universe Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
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
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(11,4-11,8); use=FStar.SizeT.fsti(11,4-11,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.SizeT.fits @x0) Prims.prop))
    :pattern ((FStar.SizeT.fits @x0))
    :qid typing_FStar.SizeT.fits))
  :named typing_FStar.SizeT.fits))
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0c72d4d5ec70be01087f57437ac64c2e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
      (=
       (FStar.Seq.Base.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
         (=
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x4 @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; haseq for Tm_refine_0c72d4d5ec70be01087f57437ac64c2e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
(declare-fun Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named refinement_kinding_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named refinement_interpretation_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
; haseq for Tm_refine_58cd7f24ed8e9a6f781924cb0298c272
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named haseqTm_refine_58cd7f24ed8e9a6f781924cb0298c272))
; Encoding query formula : forall (elt: Type)
;   (a: Pulse.Lib.Array.Core.array elt)
;   (p: PulseCore.FractionalPermission.perm)
;   (x: FStar.Seq.Base.seq elt)
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option elt)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length x == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index x i) == FStar.Seq.Base.index _s'4 i)))
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Array.Core.length a == FStar.Seq.Base.length _s'4)).
;   Pulse.Lib.Array.Core.length a == FStar.Seq.Base.length x
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): check_return
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): check_assert
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(71,2-71,22): check_assert
; @Pulse.Lib.Array.PtsTo.fst(71,2-71,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(71,2-73,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.pts_to_len] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 a @x0 @x1 @x4)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(65,11-69,40); use=Pulse.Lib.Array.PtsTo.fst(65,11-69,40)
      (or
       label_1
       ;; def=Pulse.Lib.Array.PtsTo.fst(65,11-69,40); use=Pulse.Lib.Array.PtsTo.fst(65,11-69,40)
       (= (Pulse.Lib.Array.Core.length a @x0 @x1) (FStar.Seq.Base.length a @x0 @x3))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.pts_to_len, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0c72d4d5ec70be01087f57437ac64c2e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
      (=
       (FStar.Seq.Base.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
         (=
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x4 @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; haseq for Tm_refine_0c72d4d5ec70be01087f57437ac64c2e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
(declare-fun Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named refinement_kinding_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named refinement_interpretation_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
; haseq for Tm_refine_58cd7f24ed8e9a6f781924cb0298c272
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named haseqTm_refine_58cd7f24ed8e9a6f781924cb0298c272))
(declare-fun Tm_refine_bb31455a80e86b07d5b40728540ddcd0 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(65,11-69,40); use=Pulse.Lib.Array.PtsTo.fst(65,11-69,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_bb31455a80e86b07d5b40728540ddcd0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_bb31455a80e86b07d5b40728540ddcd0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bb31455a80e86b07d5b40728540ddcd0))
  :named refinement_kinding_Tm_refine_bb31455a80e86b07d5b40728540ddcd0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(65,11-69,40); use=Pulse.Lib.Array.PtsTo.fst(65,11-69,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bb31455a80e86b07d5b40728540ddcd0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(65,11-69,40); use=Pulse.Lib.Array.PtsTo.fst(65,11-69,40)
      (= (Pulse.Lib.Array.Core.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bb31455a80e86b07d5b40728540ddcd0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_bb31455a80e86b07d5b40728540ddcd0))
  :named refinement_interpretation_Tm_refine_bb31455a80e86b07d5b40728540ddcd0))
; haseq for Tm_refine_bb31455a80e86b07d5b40728540ddcd0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(65,11-69,40); use=Pulse.Lib.Array.PtsTo.fst(65,11-69,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bb31455a80e86b07d5b40728540ddcd0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_bb31455a80e86b07d5b40728540ddcd0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_bb31455a80e86b07d5b40728540ddcd0))
  :named haseqTm_refine_bb31455a80e86b07d5b40728540ddcd0))
; Encoding query formula : forall (elt: Type) (a: Pulse.Lib.Array.Core.array elt) (p: PulseCore.FractionalPermission.perm)
;   (x: FStar.Seq.Base.seq elt)
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option elt)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length x == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index x i) == FStar.Seq.Base.index _s'4 i)))
;   (__: Prims.unit) (__: Prims.squash (Pulse.Lib.Array.Core.length a == FStar.Seq.Base.length _s'4))
;   (__: Prims.unit) (__: Prims.squash (Pulse.Lib.Array.Core.length a == FStar.Seq.Base.length x)).
;   Pulse.Lib.Array.Core.length a == FStar.Seq.Base.length x
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): check_return
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): check_assert
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(71,2-71,22): check_assert
; @Pulse.Lib.Array.PtsTo.fst(71,2-71,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(71,2-73,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.pts_to_len] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 a @x0 @x1 @x4))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_bb31455a80e86b07d5b40728540ddcd0 a @x0 @x1 @x3)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(65,11-69,40); use=Pulse.Lib.Array.PtsTo.fst(65,11-69,40)
      (or
       label_1
       ;; def=Pulse.Lib.Array.PtsTo.fst(65,11-69,40); use=Pulse.Lib.Array.PtsTo.fst(65,11-69,40)
       (= (Pulse.Lib.Array.Core.length a @x0 @x1) (FStar.Seq.Base.length a @x0 @x3))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.pts_to_len, 2)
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
(declare-fun Tm_refine_0c72d4d5ec70be01087f57437ac64c2e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
      (=
       (FStar.Seq.Base.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
         (=
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x4 @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; haseq for Tm_refine_0c72d4d5ec70be01087f57437ac64c2e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-71,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-71,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
(declare-fun Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named refinement_kinding_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
      (=
       (Pulse.Lib.Array.Core.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named refinement_interpretation_Tm_refine_58cd7f24ed8e9a6f781924cb0298c272))
; haseq for Tm_refine_58cd7f24ed8e9a6f781924cb0298c272
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-72,19); use=Pulse.Lib.Array.PtsTo.fst(29,19-72,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_58cd7f24ed8e9a6f781924cb0298c272))
  :named haseqTm_refine_58cd7f24ed8e9a6f781924cb0298c272))
; Encoding query formula : forall (elt: Type)
;   (a: Pulse.Lib.Array.Core.array elt)
;   (p: PulseCore.FractionalPermission.perm)
;   (x: FStar.Seq.Base.seq elt)
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option elt)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length x == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index x i) == FStar.Seq.Base.index _s'4 i)))
;   (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.Array.Core.length a == FStar.Seq.Base.length _s'4)).
;   FStar.Seq.Base.length x == FStar.Seq.Base.length _s'4 /\
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length _s'4 ==>
;       FStar.Pervasives.Native.Some (FStar.Seq.Base.index x i) == FStar.Seq.Base.index _s'4 i)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): check_assert
; @Pulse.Lib.Array.PtsTo.fst(73,2-73,20): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(72,2-73,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(71,2-71,22): check_assert
; @Pulse.Lib.Array.PtsTo.fst(71,2-71,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(71,2-73,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.pts_to_len] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_58cd7f24ed8e9a6f781924cb0298c272 a @x0 @x1 @x4)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-73,20); use=Pulse.Lib.Array.PtsTo.fst(29,24-73,20)
      (and
       ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-73,20); use=Pulse.Lib.Array.PtsTo.fst(29,24-73,20)
       (or
        label_1
        ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-73,20); use=Pulse.Lib.Array.PtsTo.fst(29,24-73,20)
        (=
         (FStar.Seq.Base.length a @x0 @x3)
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x4))))
       ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.nat)
           ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
           (<
            (BoxInt_proj_0 @x8)
            (BoxInt_proj_0
             (FStar.Seq.Base.length
              a
              (FStar.Pervasives.Native.option a @x0)
              (FStar.Ghost.reveal
               a
               (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))
               @x4)))))
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
          (or
           label_2
           ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
           (=
            (FStar.Pervasives.Native.Some a @x0 (FStar.Seq.Base.index a @x0 @x3 @x8))
            (FStar.Seq.Base.index
             a
             (FStar.Pervasives.Native.option a @x0)
             (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x4)
             @x8))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.pts_to_len, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Pulse.Lib.Array.Core.is_null (Universe Term Term) Term)
(declare-fun Pulse.Lib.Array.Core.null (Universe Term) Term)
(declare-fun Tm_refine_52f8a5223f7d0f6aecba20e79a02f361 (Universe Term Term) Term)
; haseq for Tm_refine_52f8a5223f7d0f6aecba20e79a02f361
;;; Fact-ids: Name Pulse.Lib.Array.Core.is_null; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(47,30-47,58); use=Pulse.Lib.Array.Core.fsti(47,30-47,58)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_52f8a5223f7d0f6aecba20e79a02f361 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_52f8a5223f7d0f6aecba20e79a02f361 @u0 @x1 @x2))))
    :qid haseqTm_refine_52f8a5223f7d0f6aecba20e79a02f361))
  :named haseqTm_refine_52f8a5223f7d0f6aecba20e79a02f361))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Array.Core.is_null; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(47,30-47,58); use=Pulse.Lib.Array.Core.fsti(47,30-47,58)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_52f8a5223f7d0f6aecba20e79a02f361 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.Array.Core.fsti(47,38-47,57); use=Pulse.Lib.Array.Core.fsti(47,38-47,57)
      (iff
       ;; def=Pulse.Lib.Array.Core.fsti(47,30-47,31); use=Pulse.Lib.Array.Core.fsti(47,38-47,39)
       (BoxBool_proj_0 @x1)
       ;; def=Pulse.Lib.Array.Core.fsti(47,45-47,57); use=Pulse.Lib.Array.Core.fsti(47,45-47,57)
       (= @x3 (Pulse.Lib.Array.Core.null @u2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_52f8a5223f7d0f6aecba20e79a02f361 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_52f8a5223f7d0f6aecba20e79a02f361))
  :named refinement_interpretation_Tm_refine_52f8a5223f7d0f6aecba20e79a02f361))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Array.Core.is_null; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(47,30-47,58); use=Pulse.Lib.Array.Core.fsti(47,30-47,58)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_52f8a5223f7d0f6aecba20e79a02f361 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_52f8a5223f7d0f6aecba20e79a02f361 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_52f8a5223f7d0f6aecba20e79a02f361))
  :named refinement_kinding_Tm_refine_52f8a5223f7d0f6aecba20e79a02f361))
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
;;; Fact-ids: Name Pulse.Lib.Array.Core.is_null; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(47,4-47,11); use=Pulse.Lib.Array.Core.fsti(47,4-47,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Array.Core.array @u0 @x1)))
     (HasType
      (Pulse.Lib.Array.Core.is_null @u0 @x1 @x2)
      (Tm_refine_52f8a5223f7d0f6aecba20e79a02f361 @u0 @x2 @x1)))
    :pattern ((Pulse.Lib.Array.Core.is_null @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Array.Core.is_null))
  :named typing_Pulse.Lib.Array.Core.is_null))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Array.Core.null; Namespace Pulse.Lib.Array.Core
(assert
 (! ;; def=Pulse.Lib.Array.Core.fsti(46,4-46,8); use=Pulse.Lib.Array.Core.fsti(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.Array.Core.null @u0 @x1) (Pulse.Lib.Array.Core.array @u0 @x1)))
    :pattern ((Pulse.Lib.Array.Core.null @u0 @x1))
    :qid typing_Pulse.Lib.Array.Core.null))
  :named typing_Pulse.Lib.Array.Core.null))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0c72d4d5ec70be01087f57437ac64c2e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
      (=
       (FStar.Seq.Base.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
         (=
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x4 @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; haseq for Tm_refine_0c72d4d5ec70be01087f57437ac64c2e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.Array.Core.array a)
;   (v: FStar.Seq.Base.seq a)
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length v == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i) == FStar.Seq.Base.index _s'4 i)))
;   (__: Prims.unit)
;   (__: Prims.squash (Prims.op_Negation (Pulse.Lib.Array.Core.is_null r))).
;   Prims.op_Negation (Pulse.Lib.Array.Core.is_null r)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): check_return
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): check_assert
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(81,2-81,22): check_assert
; @Pulse.Lib.Array.PtsTo.fst(81,2-81,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(81,2-83,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.pts_to_not_null] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (Prims.squash (Prims.b2t (Prims.op_Negation (Pulse.Lib.Array.Core.is_null a @x0 @x2))))))
      (or label_1 (not (BoxBool_proj_0 (Pulse.Lib.Array.Core.is_null a @x0 @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.pts_to_not_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0c72d4d5ec70be01087f57437ac64c2e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
      (=
       (FStar.Seq.Base.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
         (=
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x4 @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; haseq for Tm_refine_0c72d4d5ec70be01087f57437ac64c2e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; Encoding query formula : forall (a: Type) (p: PulseCore.FractionalPermission.perm) (r: Pulse.Lib.Array.Core.array a)
;   (v: FStar.Seq.Base.seq a)
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length v == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i) == FStar.Seq.Base.index _s'4 i)))
;   (__: Prims.unit) (__: Prims.squash (Prims.op_Negation (Pulse.Lib.Array.Core.is_null r)))
;   (__: Prims.unit) (__: Prims.squash (Prims.op_Negation (Pulse.Lib.Array.Core.is_null r))).
;   Prims.op_Negation (Pulse.Lib.Array.Core.is_null r)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): check_return
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): Tm_Return
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): check_assert
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(81,2-81,22): check_assert
; @Pulse.Lib.Array.PtsTo.fst(81,2-81,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(81,2-83,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.pts_to_not_null] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (Prims.squash (Prims.b2t (Prims.op_Negation (Pulse.Lib.Array.Core.is_null a @x0 @x2)))))
       (HasType @x8 Prims.unit)
       (HasType
        @x9
        (Prims.squash (Prims.b2t (Prims.op_Negation (Pulse.Lib.Array.Core.is_null a @x0 @x2))))))
      (or label_1 (not (BoxBool_proj_0 (Pulse.Lib.Array.Core.is_null a @x0 @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Array.PtsTo.pts_to_not_null, 2)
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
(declare-fun Tm_refine_0c72d4d5ec70be01087f57437ac64c2e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_kinding_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
      (=
       (FStar.Seq.Base.length @u2 @x3 @x4)
       (FStar.Seq.Base.length
        @u2
        (FStar.Pervasives.Native.option @u2 @x3)
        (FStar.Ghost.reveal
         @u2
         (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
         @x5)))
      ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
          (<
           (BoxInt_proj_0 @x6)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u2
             (FStar.Pervasives.Native.option @u2 @x3)
             (FStar.Ghost.reveal
              @u2
              (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
              @x5)))))
         ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
         (=
          (FStar.Pervasives.Native.Some @u2 @x3 (FStar.Seq.Base.index @u2 @x3 @x4 @x6))
          (FStar.Seq.Base.index
           @u2
           (FStar.Pervasives.Native.option @u2 @x3)
           (FStar.Ghost.reveal
            @u2
            (FStar.Seq.Base.seq @u2 (FStar.Pervasives.Native.option @u2 @x3))
            @x5)
           @x6)))
        :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named refinement_interpretation_Tm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; haseq for Tm_refine_0c72d4d5ec70be01087f57437ac64c2e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-81,22); use=Pulse.Lib.Array.PtsTo.fst(29,19-81,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
  :named haseqTm_refine_0c72d4d5ec70be01087f57437ac64c2e))
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.Array.Core.array a)
;   (v: FStar.Seq.Base.seq a)
;   (_s'4: FStar.Ghost.erased (FStar.Seq.Base.seq (FStar.Pervasives.Native.option a)))
;   (__:
;   Prims.squash (FStar.Seq.Base.length v == FStar.Seq.Base.length _s'4 /\
;       (forall (i: Prims.nat).
;           i < FStar.Seq.Base.length _s'4 ==>
;           FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i) == FStar.Seq.Base.index _s'4 i)))
;   (__: Prims.unit)
;   (__: Prims.squash (Prims.op_Negation (Pulse.Lib.Array.Core.is_null r))).
;   FStar.Seq.Base.length v == FStar.Seq.Base.length _s'4 /\
;   (forall (i: Prims.nat).
;       i < FStar.Seq.Base.length _s'4 ==>
;       FStar.Pervasives.Native.Some (FStar.Seq.Base.index v i) == FStar.Seq.Base.index _s'4 i)
; Context: While encoding a query
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): check_assert
; @Pulse.Lib.Array.PtsTo.fst(83,2-83,20): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): check_bind
; @Pulse.Lib.Array.PtsTo.fst(82,2-83,21): Tm_Bind
; @Pulse.Lib.Array.PtsTo.fst(81,2-81,22): check_assert
; @Pulse.Lib.Array.PtsTo.fst(81,2-81,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Array.PtsTo.fst(81,2-83,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Array.PtsTo.pts_to_not_null] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.Array.Core.array a @x0))
       (HasType @x3 (FStar.Seq.Base.seq a @x0))
       (HasType
        @x4
        (FStar.Ghost.erased a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))))
       (HasType @x5 (Tm_refine_0c72d4d5ec70be01087f57437ac64c2e a @x0 @x3 @x4))
       (HasType @x6 Prims.unit)
       (HasType
        @x7
        (Prims.squash (Prims.b2t (Prims.op_Negation (Pulse.Lib.Array.Core.is_null a @x0 @x2))))))
      ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-83,20); use=Pulse.Lib.Array.PtsTo.fst(29,24-83,20)
      (and
       ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-83,20); use=Pulse.Lib.Array.PtsTo.fst(29,24-83,20)
       (or
        label_1
        ;; def=Pulse.Lib.Array.PtsTo.fst(29,38-83,20); use=Pulse.Lib.Array.PtsTo.fst(29,24-83,20)
        (=
         (FStar.Seq.Base.length a @x0 @x3)
         (FStar.Seq.Base.length
          a
          (FStar.Pervasives.Native.option a @x0)
          (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x4))))
       ;; def=Pulse.Lib.Array.PtsTo.fst(31,6-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,6-31,83)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.nat)
           ;; def=Pulse.Lib.Array.PtsTo.fst(31,23-31,40); use=Pulse.Lib.Array.PtsTo.fst(31,23-31,40)
           (<
            (BoxInt_proj_0 @x8)
            (BoxInt_proj_0
             (FStar.Seq.Base.length
              a
              (FStar.Pervasives.Native.option a @x0)
              (FStar.Ghost.reveal
               a
               (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0))
               @x4)))))
          ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
          (or
           label_2
           ;; def=Pulse.Lib.Array.PtsTo.fst(31,45-31,83); use=Pulse.Lib.Array.PtsTo.fst(31,45-31,83)
           (=
            (FStar.Pervasives.Native.Some a @x0 (FStar.Seq.Base.index a @x0 @x3 @x8))
            (FStar.Seq.Base.index
             a
             (FStar.Pervasives.Native.option a @x0)
             (FStar.Ghost.reveal a (FStar.Seq.Base.seq a (FStar.Pervasives.Native.option a @x0)) @x4)
             @x8))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Array.PtsTo.pts_to_not_null, 3)
; STATUS: unsat
