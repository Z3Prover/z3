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
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; Constructor
(declare-fun Pulse.Lib.Box.B (Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Box.B_@a (Term) Term)
; Projector
(declare-fun Pulse.Lib.Box.B_@r (Term) Term)
(declare-fun Pulse.Lib.Box.__proj__B__item__r (Term Term) Term)
; Constructor
(declare-fun Pulse.Lib.Box.box (Term) Term)
; token
(declare-fun Pulse.Lib.Box.box@tok () Term)
(declare-fun Pulse.Lib.Box.null (Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Reference.is_null (Universe Term Term) Term)
(declare-fun Pulse.Lib.Reference.null (Universe Term) Term)
(declare-fun Pulse.Lib.Reference.ref (Universe Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_153de5ca8b87798cb16a3251bd69cf03 (Universe Term Term) Term)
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
; Discriminator definition
(define-fun is-Pulse.Lib.Box.B ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (= __@x0 (Pulse.Lib.Box.B (Pulse.Lib.Box.B_@a __@x0) (Pulse.Lib.Box.B_@r __@x0)))))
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
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,15-26,16); use=Pulse.Lib.Box.fst(26,15-26,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 111 (Term_constr_id (Pulse.Lib.Box.B @x0 @x1)))
    :pattern ((Pulse.Lib.Box.B @x0 @x1))
    :qid constructor_distinct_Pulse.Lib.Box.B))
  :named constructor_distinct_Pulse.Lib.Box.B))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,5-26,8); use=Pulse.Lib.Box.fst(26,5-26,8)
  (forall ((@x0 Term))
   (! (= 104 (Term_constr_id (Pulse.Lib.Box.box @x0)))
    :pattern ((Pulse.Lib.Box.box @x0))
    :qid constructor_distinct_Pulse.Lib.Box.box))
  :named constructor_distinct_Pulse.Lib.Box.box))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,15-26,16); use=Pulse.Lib.Box.fst(26,15-26,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Box.B @x1 @x2) (Pulse.Lib.Box.box @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Pulse.Lib.Reference.ref U_zero @x3))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Box.B @x1 @x2) (Pulse.Lib.Box.box @x3)))
    :qid data_elim_Pulse.Lib.Box.B))
  :named data_elim_Pulse.Lib.Box.B))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,15-26,16); use=Pulse.Lib.Box.fst(26,15-26,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Pulse.Lib.Reference.ref U_zero @x1)))
     (HasTypeFuel @u0 (Pulse.Lib.Box.B @x1 @x2) (Pulse.Lib.Box.box @x1)))
    :pattern ((HasTypeFuel @u0 (Pulse.Lib.Box.B @x1 @x2) (Pulse.Lib.Box.box @x1)))
    :qid data_typing_intro_Pulse.Lib.Box.B@tok))
  :named data_typing_intro_Pulse.Lib.Box.B@tok))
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
; Equation for Pulse.Lib.Box.null
;;; Fact-ids: Name Pulse.Lib.Box.null; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(28,4-28,8); use=Pulse.Lib.Box.fst(28,4-28,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Box.null @x0) (Pulse.Lib.Box.B @x0 (Pulse.Lib.Reference.null U_zero @x0)))
    :pattern ((Pulse.Lib.Box.null @x0))
    :qid equation_Pulse.Lib.Box.null))
  :named equation_Pulse.Lib.Box.null))
; fresh token
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! (= 105 (Term_constr_id Pulse.Lib.Box.box@tok)) :named fresh_token_Pulse.Lib.Box.box@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,5-26,8); use=Pulse.Lib.Box.fst(26,5-26,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Lib.Box.box @x2))
     (and (is-Pulse.Lib.Box.B @x1) (= @x2 (Pulse.Lib.Box.B_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Lib.Box.box @x2)))
    :qid fuel_guarded_inversion_Pulse.Lib.Box.box))
  :named fuel_guarded_inversion_Pulse.Lib.Box.box))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
; haseq for Tm_refine_153de5ca8b87798cb16a3251bd69cf03
;;; Fact-ids: Name Pulse.Lib.Reference.is_null; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(32,29-32,56); use=Pulse.Lib.Reference.fsti(32,29-32,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_153de5ca8b87798cb16a3251bd69cf03 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_153de5ca8b87798cb16a3251bd69cf03 @u0 @x1 @x2))))
    :qid haseqTm_refine_153de5ca8b87798cb16a3251bd69cf03))
  :named haseqTm_refine_153de5ca8b87798cb16a3251bd69cf03))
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
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! (and
   (IsTotFun Pulse.Lib.Box.box@tok)
   ;; def=Pulse.Lib.Box.fst(26,5-26,8); use=Pulse.Lib.Box.fst(26,5-26,8)
   (forall ((@x0 Term))
    (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (Pulse.Lib.Box.box @x0) (Tm_type U_zero)))
     :pattern ((Pulse.Lib.Box.box @x0))
     :qid kinding_Pulse.Lib.Box.box@tok)))
  :named kinding_Pulse.Lib.Box.box@tok))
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
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Box.__proj__B__item__r; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,19-26,20); use=Pulse.Lib.Box.fst(26,19-26,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Box.__proj__B__item__r @x0 @x1) (Pulse.Lib.Box.B_@r @x1))
    :pattern ((Pulse.Lib.Box.__proj__B__item__r @x0 @x1))
    :qid proj_equation_Pulse.Lib.Box.B_@r))
  :named proj_equation_Pulse.Lib.Box.B_@r))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,15-26,16); use=Pulse.Lib.Box.fst(26,15-26,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Box.B_@a (Pulse.Lib.Box.B @x0 @x1)) @x0)
    :pattern ((Pulse.Lib.Box.B @x0 @x1))
    :qid projection_inverse_Pulse.Lib.Box.B_@a))
  :named projection_inverse_Pulse.Lib.Box.B_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,15-26,16); use=Pulse.Lib.Box.fst(26,15-26,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Box.B_@r (Pulse.Lib.Box.B @x0 @x1)) @x1)
    :pattern ((Pulse.Lib.Box.B @x0 @x1))
    :qid projection_inverse_Pulse.Lib.Box.B_@r))
  :named projection_inverse_Pulse.Lib.Box.B_@r))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Reference.is_null; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(32,29-32,56); use=Pulse.Lib.Reference.fsti(32,29-32,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_153de5ca8b87798cb16a3251bd69cf03 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.Reference.fsti(32,36-32,55); use=Pulse.Lib.Reference.fsti(32,36-32,55)
      (iff
       ;; def=Pulse.Lib.Reference.fsti(32,29-32,30); use=Pulse.Lib.Reference.fsti(32,36-32,37)
       (BoxBool_proj_0 @x1)
       ;; def=Pulse.Lib.Reference.fsti(32,43-32,55); use=Pulse.Lib.Reference.fsti(32,43-32,55)
       (= @x3 (Pulse.Lib.Reference.null @u2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_153de5ca8b87798cb16a3251bd69cf03 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_153de5ca8b87798cb16a3251bd69cf03))
  :named refinement_interpretation_Tm_refine_153de5ca8b87798cb16a3251bd69cf03))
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
;;; Fact-ids: Name Pulse.Lib.Reference.is_null; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(32,29-32,56); use=Pulse.Lib.Reference.fsti(32,29-32,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_153de5ca8b87798cb16a3251bd69cf03 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_153de5ca8b87798cb16a3251bd69cf03 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_153de5ca8b87798cb16a3251bd69cf03))
  :named refinement_kinding_Tm_refine_153de5ca8b87798cb16a3251bd69cf03))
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
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,15-26,16); use=Pulse.Lib.Box.fst(26,15-26,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Lib.Box.B @x1 @x2) (Pulse.Lib.Box.box @x3))
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (Pulse.Lib.Box.B @x1 @x2))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Lib.Box.B @x1 @x2) (Pulse.Lib.Box.box @x3)))
    :qid subterm_ordering_Pulse.Lib.Box.B))
  :named subterm_ordering_Pulse.Lib.Box.B))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Box.box; Namespace Pulse.Lib.Box; Name Pulse.Lib.Box.B; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,5-26,8); use=Pulse.Lib.Box.fst(26,5-26,8)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Box.box@tok @x0) (Pulse.Lib.Box.box @x0))
    :pattern ((ApplyTT Pulse.Lib.Box.box@tok @x0))
    :pattern ((Pulse.Lib.Box.box @x0))
    :qid token_correspondence_Pulse.Lib.Box.box@tok))
  :named token_correspondence_Pulse.Lib.Box.box@tok))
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
;;; Fact-ids: Name Pulse.Lib.Box.__proj__B__item__r; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(26,19-26,20); use=Pulse.Lib.Box.fst(26,19-26,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Box.box @x0)))
     (HasType (Pulse.Lib.Box.__proj__B__item__r @x0 @x1) (Pulse.Lib.Reference.ref U_zero @x0)))
    :pattern ((Pulse.Lib.Box.__proj__B__item__r @x0 @x1))
    :qid typing_Pulse.Lib.Box.__proj__B__item__r))
  :named typing_Pulse.Lib.Box.__proj__B__item__r))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Box.null; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(28,4-28,8); use=Pulse.Lib.Box.fst(28,4-28,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.Lib.Box.null @x0) (Pulse.Lib.Box.box @x0)))
    :pattern ((Pulse.Lib.Box.null @x0))
    :qid typing_Pulse.Lib.Box.null))
  :named typing_Pulse.Lib.Box.null))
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
;;; Fact-ids: Name Pulse.Lib.Reference.is_null; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(32,4-32,11); use=Pulse.Lib.Reference.fsti(32,4-32,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1)))
     (HasType
      (Pulse.Lib.Reference.is_null @u0 @x1 @x2)
      (Tm_refine_153de5ca8b87798cb16a3251bd69cf03 @u0 @x2 @x1)))
    :pattern ((Pulse.Lib.Reference.is_null @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Reference.is_null))
  :named typing_Pulse.Lib.Reference.is_null))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Reference.null; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(30,4-30,8); use=Pulse.Lib.Reference.fsti(30,4-30,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.Reference.null @u0 @x1) (Pulse.Lib.Reference.ref @u0 @x1)))
    :pattern ((Pulse.Lib.Reference.null @u0 @x1))
    :qid typing_Pulse.Lib.Reference.null))
  :named typing_Pulse.Lib.Reference.null))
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
; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Box.box a).
;   (* - Could not prove post-condition *)
;   (Pulse.Lib.Reference.is_null r.r <==> r.r == Pulse.Lib.Reference.null) ==>
;   (Pulse.Lib.Reference.is_null r.r <==> r == Pulse.Lib.Box.null)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_null’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       ;; def=Pulse.Lib.Reference.fsti(32,36-32,55); use=Pulse.Lib.Box.fst(32,2-32,20)
       (iff
        ;; def=Pulse.Lib.Reference.fsti(32,29-32,30); use=Pulse.Lib.Box.fst(32,2-32,20)
        (BoxBool_proj_0
         (Pulse.Lib.Reference.is_null U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))
        ;; def=Pulse.Lib.Reference.fsti(32,43-32,55); use=Pulse.Lib.Box.fst(32,2-32,20)
        (= (Pulse.Lib.Box.__proj__B__item__r @x0 @x1) (Pulse.Lib.Reference.null U_zero @x0))))
      ;; def=Pulse.Lib.Box.fst(31,11-31,30); use=Pulse.Lib.Box.fst(32,2-32,20)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(31,11-31,30); use=Pulse.Lib.Box.fst(32,2-32,20)
       (iff
        ;; def=Pulse.Lib.Box.fst(31,4-31,5); use=Pulse.Lib.Box.fst(32,2-32,20)
        (BoxBool_proj_0
         (Pulse.Lib.Reference.is_null U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))
        ;; def=Pulse.Lib.Box.fst(31,18-31,30); use=Pulse.Lib.Box.fst(32,2-32,20)
        (= @x1 (Pulse.Lib.Box.null @x0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.is_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Box.pts_to (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Box.pts_to@tok () Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Pulse.Lib.Reference.is_full_ref (Universe Term Term) Term)
(declare-fun Pulse.Lib.Reference.pts_to (Universe Term Term Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; [@@@ mkey]b: box a -> v: a -> slprop
(declare-fun Tm_arrow_7670bae0352c407d829ca9817ff9c8db () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Box.has_pts_to_box; Namespace Pulse.Lib.Box
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Box.pts_to@tok))
  :named @kick_partial_app_6926537299b07b7ed8a5a0f8b7cb1026))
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
; interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(40,14-40,15)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7670bae0352c407d829ca9817ff9c8db)
     (and
      ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(40,14-40,15)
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
      ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(40,14-40,15)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Box_interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db.2))
      ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(40,14-40,15)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Pulse.Lib.Box.box @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.Box_interpretation_Tm_arrow_7670bae0352c407d829ca9817ff9c8db.3))
      ;; def=Pulse.Lib.Box.fsti(37,13-40,25); use=Pulse.Lib.Box.fsti(40,14-40,15)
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
; Equation for Pulse.Lib.Box.pts_to
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(34,4-34,10); use=Pulse.Lib.Box.fst(34,4-34,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Reference.pts_to U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1) @x2 @x3)
      (Pulse.Lib.Core.pure
       (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))))
    :pattern ((Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Box.pts_to))
  :named equation_Pulse.Lib.Box.pts_to))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(34,4-34,10); use=Pulse.Lib.Box.fst(34,4-34,10)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Box.pts_to@tok Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
     ;; def=Pulse.Lib.Box.fst(34,4-34,10); use=Pulse.Lib.Box.fst(34,4-34,10)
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
; kinding_Tm_arrow_7670bae0352c407d829ca9817ff9c8db
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! (HasType
   Tm_arrow_7670bae0352c407d829ca9817ff9c8db
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_7670bae0352c407d829ca9817ff9c8db))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(34,4-34,10); use=Pulse.Lib.Box.fst(34,4-34,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Box.pts_to@tok @x0) @x1) @x2) @x3)
     (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Box.pts_to@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_Pulse.Lib.Box.pts_to))
  :named token_correspondence_Pulse.Lib.Box.pts_to))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Pulse.Lib.Box.pts_to; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(34,4-34,10); use=Pulse.Lib.Box.fst(34,4-34,10)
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
;;; Fact-ids: Name Pulse.Lib.Reference.is_full_ref; Namespace Pulse.Lib.Reference
(assert
 (! ;; def=Pulse.Lib.Reference.fsti(52,4-52,15); use=Pulse.Lib.Reference.fsti(52,4-52,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Reference.ref @u0 @x1)))
     (HasType (Pulse.Lib.Reference.is_full_ref @u0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.Lib.Reference.is_full_ref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Reference.is_full_ref))
  :named typing_Pulse.Lib.Reference.is_full_ref))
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
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (_: Pulse.Lib.Box.box a) (_: PulseCore.FractionalPermission.perm) (_: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.Box.pts_to _ _) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Box.fst(38,28-38,30)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.Box.fsti(50,10-50,36); use=Pulse.Lib.Box.fst(38,28-38,30)
              (or
               label_2
               ;; def=Pulse.Lib.Box.fsti(50,10-50,36); use=Pulse.Lib.Box.fst(38,28-38,30)
               (Valid
                ;; def=Pulse.Lib.Box.fsti(50,10-50,36); use=Pulse.Lib.Box.fst(38,28-38,30)
                (Pulse.Lib.Core.timeless (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Box.fst(38,28-38,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Box.fst(38,28-38,30)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Box.fst(38,28-38,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Box.fst(38,28-38,30)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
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

; QUERY ID: (Pulse.Lib.Box.pts_to_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (x: a)
;   (r: Pulse.Lib.Reference.ref a)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r)).
;   Pulse.Lib.Reference.is_full_ref r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(49,2-49,21): check_assert
; @Pulse.Lib.Box.fst(49,2-49,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(47,1-50,8): check_bind
; @Pulse.Lib.Box.fst(47,1-50,8): Tm_Bind
; @Pulse.Lib.Box.fst(47,1-50,8): check_tot_bind
; @Pulse.Lib.Box.fst(47,1-50,8): Tm_TotBind
; @Pulse.Lib.Box.fst(47,1-50,8): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.alloc] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 @x0)
       (HasType @x2 (Pulse.Lib.Reference.ref U_zero @x0))
       (HasType @x3 (Prims.squash (Pulse.Lib.Reference.is_full_ref U_zero @x0 @x2))))
      ;; def=Pulse.Lib.Box.fst(44,23-49,18); use=Pulse.Lib.Box.fst(34,49-49,18)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(44,23-49,18); use=Pulse.Lib.Box.fst(34,49-49,18)
       (Valid
        ;; def=Pulse.Lib.Box.fst(44,23-49,18); use=Pulse.Lib.Box.fst(34,49-49,18)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 @x2))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.alloc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (b: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref b.r))
;   (x: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p x v)).
;   Pulse.Lib.Core.rewrites_to_p v v
; Context: While encoding a query
; @Pulse.Lib.Box.fst(62,2-62,3): check_return
; @Pulse.Lib.Box.fst(62,2-62,3): Tm_Return
; @Pulse.Lib.Box.fst(61,2-61,22): check_assert
; @Pulse.Lib.Box.fst(61,2-61,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(59,25-62,3): check_bind
; @Pulse.Lib.Box.fst(59,25-62,3): Tm_Bind
; @Pulse.Lib.Box.fst(59,25-62,3): check_tot_bind
; @Pulse.Lib.Box.fst(59,25-62,3): Tm_TotBind
; @Pulse.Lib.Box.fst(59,2-59,24): check_assert
; @Pulse.Lib.Box.fst(59,2-59,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(59,2-62,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.op_Bang] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x5 @x0)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p U_zero @x0 @x5 (FStar.Ghost.reveal U_zero @x0 @x2)))))
      ;; def=Pulse.Lib.Box.fst(54,29-59,23); use=Pulse.Lib.Box.fst(54,29-59,23)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(54,29-59,23); use=Pulse.Lib.Box.fst(54,29-59,23)
       (Valid
        ;; def=Pulse.Lib.Box.fst(54,29-59,23); use=Pulse.Lib.Box.fst(54,29-59,23)
        (Pulse.Lib.Core.rewrites_to_p
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero @x0 @x2)
         (FStar.Ghost.reveal U_zero @x0 @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.op_Bang, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (b: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref b.r))
;   (x: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p x v))
;   (__: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p __ v)).
;   Pulse.Lib.Core.rewrites_to_p __ v
; Context: While encoding a query
; @Pulse.Lib.Box.fst(62,2-62,3): check_return
; @Pulse.Lib.Box.fst(62,2-62,3): Tm_Return
; @Pulse.Lib.Box.fst(61,2-61,22): check_assert
; @Pulse.Lib.Box.fst(61,2-61,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(59,25-62,3): check_bind
; @Pulse.Lib.Box.fst(59,25-62,3): Tm_Bind
; @Pulse.Lib.Box.fst(59,25-62,3): check_tot_bind
; @Pulse.Lib.Box.fst(59,25-62,3): Tm_TotBind
; @Pulse.Lib.Box.fst(59,2-59,24): check_assert
; @Pulse.Lib.Box.fst(59,2-59,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(59,2-62,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.op_Bang] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x5 @x0)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p U_zero @x0 @x5 (FStar.Ghost.reveal U_zero @x0 @x2))))
       (HasType @x7 @x0)
       (HasType
        @x8
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p U_zero @x0 @x7 (FStar.Ghost.reveal U_zero @x0 @x2)))))
      ;; def=Pulse.Lib.Box.fst(54,43-57,25); use=Pulse.Lib.Box.fst(54,43-57,25)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(54,43-57,25); use=Pulse.Lib.Box.fst(54,43-57,25)
       (Valid
        ;; def=Pulse.Lib.Box.fst(54,43-57,25); use=Pulse.Lib.Box.fst(54,43-57,25)
        (Pulse.Lib.Core.rewrites_to_p U_zero @x0 @x7 (FStar.Ghost.reveal U_zero @x0 @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.op_Bang, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (b: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref b.r))
;   (x: a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p x v)).
;   Pulse.Lib.Reference.is_full_ref b.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(61,2-61,22): check_assert
; @Pulse.Lib.Box.fst(61,2-61,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(59,25-62,3): check_bind
; @Pulse.Lib.Box.fst(59,25-62,3): Tm_Bind
; @Pulse.Lib.Box.fst(59,25-62,3): check_tot_bind
; @Pulse.Lib.Box.fst(59,25-62,3): Tm_TotBind
; @Pulse.Lib.Box.fst(59,2-59,24): check_assert
; @Pulse.Lib.Box.fst(59,2-59,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(59,2-62,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.op_Bang] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x5 @x0)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p U_zero @x0 @x5 (FStar.Ghost.reveal U_zero @x0 @x2)))))
      ;; def=Pulse.Lib.Box.fst(26,19-61,16); use=Pulse.Lib.Box.fst(34,49-61,16)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(26,19-61,16); use=Pulse.Lib.Box.fst(34,49-61,16)
       (Valid
        ;; def=Pulse.Lib.Box.fst(26,19-61,16); use=Pulse.Lib.Box.fst(34,49-61,16)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.op_Bang, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (b: Pulse.Lib.Box.box a)
;   (x: a)
;   (v: FStar.Ghost.erased a)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref b.r))
;   (__: Prims.unit).
;   Pulse.Lib.Reference.is_full_ref b.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(71,2-71,26): check_assert
; @Pulse.Lib.Box.fst(71,2-71,26): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(70,2-71,27): check_bind
; @Pulse.Lib.Box.fst(70,2-71,27): Tm_Bind
; @Pulse.Lib.Box.fst(70,2-71,27): check_bind
; @Pulse.Lib.Box.fst(70,2-71,27): Tm_Bind
; @Pulse.Lib.Box.fst(69,2-69,21): check_assert
; @Pulse.Lib.Box.fst(69,2-69,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(69,2-71,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.op_Colon_Equals] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 @x0)
       (HasType @x3 (FStar.Ghost.erased U_zero @x0))
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.Box.fst(26,19-71,16); use=Pulse.Lib.Box.fst(34,49-71,16)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(26,19-71,16); use=Pulse.Lib.Box.fst(34,49-71,16)
       (Valid
        ;; def=Pulse.Lib.Box.fst(26,19-71,16); use=Pulse.Lib.Box.fst(34,49-71,16)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.op_Colon_Equals, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (b: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref b.r)).
;   Pulse.Lib.Reference.is_full_ref b.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(80,2-80,12): st
; @Pulse.Lib.Box.fst(80,2-80,12): Tm_ST
; @Pulse.Lib.Box.fst(80,2-80,12): Tm_Return
; @Pulse.Lib.Box.fst(79,2-79,19): check_assert
; @Pulse.Lib.Box.fst(79,2-79,19): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(79,2-80,12): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.free] (...)’
(push) ;; push{0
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType
        @x3
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))))
      ;; def=Pulse.Lib.Box.fst(76,26-80,12); use=Pulse.Lib.Box.fst(76,26-80,10)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(76,26-80,12); use=Pulse.Lib.Box.fst(76,26-80,10)
       (Valid
        ;; def=Pulse.Lib.Box.fst(76,26-80,12); use=Pulse.Lib.Box.fst(76,26-80,10)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.free, 1)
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Box.fsti(72,13-73,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Box.fsti(69,0-73,36): post_hint_typing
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.0, 1)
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
(declare-fun Pulse.Class.PtsTo.pts_to_erased (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Class.PtsTo.pts_to_frac (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Box.has_pts_to_box (Term) Term)
(declare-fun Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 (Universe Universe Term) Term)
(declare-fun Tm_abs_8c1818fddad5ac6399541e02b038c495 (Term Universe Term Universe Term) Term)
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
; r: p -> v: FStar.Ghost.erased r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b (Term Universe Term Universe) Term)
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
; interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          (HasType @x7 (FStar.Ghost.erased @u2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b.1))
      (IsTotFun @x0)
      ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b.2))
      ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x1 @u2 @x3 @u4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b))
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
; Equation for Pulse.Class.PtsTo.pts_to_erased
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(29,9-29,22); use=Pulse.Class.PtsTo.fst(29,9-29,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.pts_to_erased @u0 @u1 @x2 @x3 @x4)
     (Pulse.Class.PtsTo.Mkhas_pts_to
      @u0
      @u1
      @x2
      (FStar.Ghost.erased @u1 @x3)
      (Tm_abs_8c1818fddad5ac6399541e02b038c495 @x2 @u1 @x3 @u0 @x4)))
    :pattern ((Pulse.Class.PtsTo.pts_to_erased @u0 @u1 @x2 @x3 @x4))
    :qid equation_Pulse.Class.PtsTo.pts_to_erased))
  :named equation_Pulse.Class.PtsTo.pts_to_erased))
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
; interpretation_Tm_abs_8c1818fddad5ac6399541e02b038c495
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(30,26-30,48); use=Pulse.Class.PtsTo.fst(30,26-30,48)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@u6 Universe) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_8c1818fddad5ac6399541e02b038c495 @x3 @u4 @x5 @u6 @x7) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u6 @u4) @x3) @x5) @x7) @x0)
       @x1)
      (FStar.Ghost.reveal @u4 @x5 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_8c1818fddad5ac6399541e02b038c495 @x3 @u4 @x5 @u6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_8c1818fddad5ac6399541e02b038c495))
  :named interpretation_Tm_abs_8c1818fddad5ac6399541e02b038c495))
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
; kinding_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType
     (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x0 @u1 @x2 @u3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x0 @u1 @x2 @u3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u1))))
    :qid kinding_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b))
  :named kinding_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b))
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
     ;; def=Pulse.Lib.Box.fsti(50,10-50,36); use=Pulse.Lib.Box.fst(38,4-38,19)
     (Valid
      ;; def=Pulse.Lib.Box.fsti(50,10-50,36); use=Pulse.Lib.Box.fst(38,4-38,19)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Box.pts_to @x0 @x1 @x2 @x3)))
    :qid lemma_Pulse.Lib.Box.pts_to_timeless))
  :named lemma_Pulse.Lib.Box.pts_to_timeless))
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
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(29,9-29,22); use=Pulse.Class.PtsTo.fst(29,9-29,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)))
     (HasType
      (Pulse.Class.PtsTo.pts_to_erased @u0 @u1 @x2 @x3 @x4)
      (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 (FStar.Ghost.erased @u1 @x3))))
    :pattern ((Pulse.Class.PtsTo.pts_to_erased @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Class.PtsTo.pts_to_erased))
  :named typing_Pulse.Class.PtsTo.pts_to_erased))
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
; typing_Tm_abs_8c1818fddad5ac6399541e02b038c495
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(30,26-30,48); use=Pulse.Class.PtsTo.fst(30,26-30,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_8c1818fddad5ac6399541e02b038c495 @x0 @u1 @x2 @u3 @x4)
     (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_8c1818fddad5ac6399541e02b038c495 @x0 @u1 @x2 @u3 @x4))
    :qid typing_Tm_abs_8c1818fddad5ac6399541e02b038c495))
  :named typing_Tm_abs_8c1818fddad5ac6399541e02b038c495))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (r: Pulse.Lib.Box.box a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (v: FStar.Ghost.erased a).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (p: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;         (* - Could not prove post-condition *)
;         p /. 2.0R >. 0.0R /\
;         (forall (return_val: PulseCore.FractionalPermission.perm).
;             return_val == p /. 2.0R ==>
;             (forall (any_result: Pulse.Class.PtsTo.frac (FStar.Ghost.erased a)).
;                 Pulse.Class.PtsTo.Frac (p /. 2.0R) v == any_result ==>
;                 (forall (any_result: Pulse.Lib.Core.slprop).
;                     r |-> Pulse.Class.PtsTo.Frac (p /. 2.0R) v == any_result ==> p /. 2.0R >. 0.0R))
;         )
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Box.share’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Box.fsti(69,0-73,36); use=Pulse.Lib.Box.fsti(69,0-73,36)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Box.fsti(70,13-73,16); use=Pulse.Lib.Box.fsti(70,13-73,16)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Box.box @x0))
         ;; def=Pulse.Lib.Box.fsti(70,22-73,16); use=Pulse.Lib.Box.fsti(70,22-73,16)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.Ghost.erased U_zero @x0))
            ;; def=Pulse.Lib.Box.fsti(70,33-73,16); use=Pulse.Lib.Box.fsti(70,33-73,16)
            (forall ((@x3 Term) (@x4 Term))
             (! (implies
               (and (HasType @x3 PulseCore.FractionalPermission.perm) (HasType @x4 Prims.unit))
               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Box.fsti(72,13-73,16)
               (and
                ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(72,25-72,27)
                (or
                 label_1
                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(72,25-72,27)
                 (Valid
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(72,25-72,27)
                  (FStar.Real.op_Greater_Dot
                   (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                   (BoxReal 0.0))))
                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Box.fsti(72,13-73,16)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 PulseCore.FractionalPermission.perm)
                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Box.fsti(72,13-73,16)
                    (= @x5 (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Box.fsti(72,13-73,16)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (Pulse.Class.PtsTo.frac U_zero (FStar.Ghost.erased U_zero @x0)))
                       ;; def=Pulse.Class.PtsTo.fst(21,41-21,42); use=Pulse.Lib.Box.fsti(72,13-73,16)
                       (=
                        (Pulse.Class.PtsTo.Frac
                         U_zero
                         (FStar.Ghost.erased U_zero @x0)
                         (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                         @x2)
                        @x6))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Box.fsti(72,13-73,16)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Pulse.Lib.Core.slprop)
                          ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Box.fsti(72,13-73,16)
                          (=
                           (Pulse.Class.PtsTo.op_Bar_Subtraction_Greater
                            U_zero
                            U_zero
                            (Pulse.Lib.Box.box @x0)
                            (Pulse.Class.PtsTo.frac U_zero (FStar.Ghost.erased U_zero @x0))
                            (Pulse.Class.PtsTo.pts_to_frac
                             U_zero
                             U_zero
                             (Pulse.Lib.Box.box @x0)
                             (FStar.Ghost.erased U_zero @x0)
                             (Pulse.Class.PtsTo.pts_to_erased
                              U_zero
                              U_zero
                              (Pulse.Lib.Box.box @x0)
                              @x0
                              (Pulse.Lib.Box.has_pts_to_box @x0)))
                            @x1
                            (Pulse.Class.PtsTo.Frac
                             U_zero
                             (FStar.Ghost.erased U_zero @x0)
                             (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                             @x2))
                           @x7))
                         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(73,25-73,27)
                         (or
                          label_2
                          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(72,13-73,16)
                          (Valid
                           ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(72,13-73,16)
                           (FStar.Real.op_Greater_Dot
                            (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                            (BoxReal 0.0)))))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4))))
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

; QUERY ID: (Pulse.Lib.Box.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Box.fst(87,10-88,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Box.fst(90,2-93,31): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.share] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Box.fst(92,7-92,13): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Box.fst(92,2-92,30): check_assert
; @Pulse.Lib.Box.fst(92,2-92,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(91,2-93,31): check_bind
; @Pulse.Lib.Box.fst(91,2-93,31): Tm_Bind
; @Pulse.Lib.Box.fst(91,2-93,31): check_bind
; @Pulse.Lib.Box.fst(91,2-93,31): Tm_Bind
; @Pulse.Lib.Box.fst(90,2-90,22): check_assert
; @Pulse.Lib.Box.fst(90,2-90,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(90,2-93,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.share] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x5 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.share, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.unit).
;   Pulse.Lib.Reference.is_full_ref r.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(93,2-93,30): check_assert
; @Pulse.Lib.Box.fst(93,2-93,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(92,2-92,30): check_assert
; @Pulse.Lib.Box.fst(92,2-92,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(91,2-93,31): check_bind
; @Pulse.Lib.Box.fst(91,2-93,31): Tm_Bind
; @Pulse.Lib.Box.fst(91,2-93,31): check_bind
; @Pulse.Lib.Box.fst(91,2-93,31): Tm_Bind
; @Pulse.Lib.Box.fst(90,2-90,22): check_assert
; @Pulse.Lib.Box.fst(90,2-90,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(90,2-93,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.share] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.Box.fst(26,19-93,15); use=Pulse.Lib.Box.fst(34,49-93,15)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(26,19-93,15); use=Pulse.Lib.Box.fst(34,49-93,15)
       (Valid
        ;; def=Pulse.Lib.Box.fst(26,19-93,15); use=Pulse.Lib.Box.fst(34,49-93,15)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.share, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Box.box a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.unit).
;   Pulse.Lib.Reference.is_full_ref r.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(92,2-92,30): check_assert
; @Pulse.Lib.Box.fst(92,2-92,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(91,2-93,31): check_bind
; @Pulse.Lib.Box.fst(91,2-93,31): Tm_Bind
; @Pulse.Lib.Box.fst(91,2-93,31): check_bind
; @Pulse.Lib.Box.fst(91,2-93,31): Tm_Bind
; @Pulse.Lib.Box.fst(90,2-90,22): check_assert
; @Pulse.Lib.Box.fst(90,2-90,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(90,2-93,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.share] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.Box.fst(26,19-92,15); use=Pulse.Lib.Box.fst(34,49-92,15)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(26,19-92,15); use=Pulse.Lib.Box.fst(34,49-92,15)
       (Valid
        ;; def=Pulse.Lib.Box.fst(26,19-92,15); use=Pulse.Lib.Box.fst(34,49-92,15)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.share, 5)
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
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Box.box a)
;   (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p0 +. p1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Box.fsti(80,13-81,25): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Box.fsti(76,0-81,25): post_hint_typing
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (r: Pulse.Lib.Box.box a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (x0: FStar.Ghost.erased a).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (x1: FStar.Ghost.erased a).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (p0: PulseCore.FractionalPermission.perm).
;           (* - Subtyping check failed\n  - Expected type Type got type Type *)
;           forall (p1: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;             (* - Could not prove post-condition *) p0 +. p1 >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Box.gather’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Box.fsti(76,0-81,25); use=Pulse.Lib.Box.fsti(76,0-81,25)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.Box.fsti(77,14-81,25); use=Pulse.Lib.Box.fsti(77,14-81,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Box.box @x0))
         ;; def=Pulse.Lib.Box.fsti(77,23-81,25); use=Pulse.Lib.Box.fsti(77,23-81,25)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.Ghost.erased U_zero @x0))
            ;; def=Pulse.Lib.Box.fsti(77,39-81,25); use=Pulse.Lib.Box.fsti(77,39-81,25)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (FStar.Ghost.erased U_zero @x0))
               ;; def=Pulse.Lib.Box.fsti(77,39-81,25); use=Pulse.Lib.Box.fsti(77,39-81,25)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 PulseCore.FractionalPermission.perm)
                  ;; def=Pulse.Lib.Box.fsti(77,58-81,25); use=Pulse.Lib.Box.fsti(77,58-81,25)
                  (forall ((@x5 Term) (@x6 Term))
                   (! (implies
                     (and (HasType @x5 PulseCore.FractionalPermission.perm) (HasType @x6 Prims.unit))
                     ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(80,26-80,28)
                     (or
                      label_1
                      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(80,26-80,28)
                      (Valid
                       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Box.fsti(80,26-80,28)
                       (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Box.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.Box.box a)
;   (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p0 +. p1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Box.fst(101,10-102,25): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Box.fst(104,2-107,31): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.gather] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.gather, 2)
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

; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Box.box a) (x0: FStar.Ghost.erased a) (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm) (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r)) (__: Prims.unit)
;   (__: Prims.squash (x0 == x1)).
;   p0 +. p1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Box.fst(107,7-107,13): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Box.fst(107,2-107,30): check_assert
; @Pulse.Lib.Box.fst(107,2-107,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(106,2-107,31): check_bind
; @Pulse.Lib.Box.fst(106,2-107,31): Tm_Bind
; @Pulse.Lib.Box.fst(106,2-107,31): check_bind
; @Pulse.Lib.Box.fst(106,2-107,31): Tm_Bind
; @Pulse.Lib.Box.fst(105,2-105,24): check_assert
; @Pulse.Lib.Box.fst(105,2-105,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(104,2-104,24): check_assert
; @Pulse.Lib.Box.fst(104,2-104,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(104,2-107,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.gather] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.gather, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Box.box a) (x0: FStar.Ghost.erased a) (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm) (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r)) (__: Prims.unit)
;   (__: Prims.squash (x0 == x1)).
;   x0 == x1
; Context: While encoding a query
; @Pulse.Lib.Box.fst(107,2-107,30): check_return
; @Pulse.Lib.Box.fst(107,2-107,30): Tm_Return
; @Pulse.Lib.Box.fst(107,2-107,30): check_assert
; @Pulse.Lib.Box.fst(107,2-107,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(106,2-107,31): check_bind
; @Pulse.Lib.Box.fst(106,2-107,31): Tm_Bind
; @Pulse.Lib.Box.fst(106,2-107,31): check_bind
; @Pulse.Lib.Box.fst(106,2-107,31): Tm_Bind
; @Pulse.Lib.Box.fst(105,2-105,24): check_assert
; @Pulse.Lib.Box.fst(105,2-105,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(104,2-104,24): check_assert
; @Pulse.Lib.Box.fst(104,2-104,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(104,2-107,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.gather] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
      ;; def=Pulse.Lib.Box.fst(98,46-102,24); use=Pulse.Lib.Box.fst(98,39-102,24)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(98,46-102,24); use=Pulse.Lib.Box.fst(98,39-102,24)
       (= @x2 @x3)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.gather, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Box.box a) (x0: FStar.Ghost.erased a) (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm) (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r)) (__: Prims.unit)
;   (__: Prims.squash (x0 == x1)) (__: Prims.unit) (__: Prims.squash (x0 == x1)).
;   x0 == x1
; Context: While encoding a query
; @Pulse.Lib.Box.fst(107,2-107,30): check_return
; @Pulse.Lib.Box.fst(107,2-107,30): Tm_Return
; @Pulse.Lib.Box.fst(107,2-107,30): check_assert
; @Pulse.Lib.Box.fst(107,2-107,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(106,2-107,31): check_bind
; @Pulse.Lib.Box.fst(106,2-107,31): Tm_Bind
; @Pulse.Lib.Box.fst(106,2-107,31): check_bind
; @Pulse.Lib.Box.fst(106,2-107,31): Tm_Bind
; @Pulse.Lib.Box.fst(105,2-105,24): check_assert
; @Pulse.Lib.Box.fst(105,2-105,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(104,2-104,24): check_assert
; @Pulse.Lib.Box.fst(104,2-104,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(104,2-107,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.gather] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
      ;; def=Pulse.Lib.Box.fst(98,46-102,24); use=Pulse.Lib.Box.fst(98,39-102,24)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(98,46-102,24); use=Pulse.Lib.Box.fst(98,39-102,24)
       (= @x2 @x3)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.gather, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0) (r: Pulse.Lib.Box.box a) (x0: FStar.Ghost.erased a) (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm) (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r)) (__: Prims.unit)
;   (__: Prims.squash (x0 == x1)).
;   Pulse.Lib.Reference.is_full_ref r.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(107,2-107,30): check_assert
; @Pulse.Lib.Box.fst(107,2-107,30): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(106,2-107,31): check_bind
; @Pulse.Lib.Box.fst(106,2-107,31): Tm_Bind
; @Pulse.Lib.Box.fst(106,2-107,31): check_bind
; @Pulse.Lib.Box.fst(106,2-107,31): Tm_Bind
; @Pulse.Lib.Box.fst(105,2-105,24): check_assert
; @Pulse.Lib.Box.fst(105,2-105,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(104,2-104,24): check_assert
; @Pulse.Lib.Box.fst(104,2-104,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(104,2-107,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.gather] (...)’
(push) ;; push{0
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
       (HasType @x1 (Pulse.Lib.Box.box @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (FStar.Ghost.erased U_zero @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1))))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
      ;; def=Pulse.Lib.Box.fst(26,19-107,15); use=Pulse.Lib.Box.fst(34,49-107,15)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(26,19-107,15); use=Pulse.Lib.Box.fst(34,49-107,15)
       (Valid
        ;; def=Pulse.Lib.Box.fst(26,19-107,15); use=Pulse.Lib.Box.fst(34,49-107,15)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.gather, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0) (p: PulseCore.FractionalPermission.perm) (q: PulseCore.FractionalPermission.perm)
;   (v0: a) (v1: a) (r: Pulse.Lib.Box.box a) (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r)) (__: Prims.unit)
;   (__: Prims.squash (v0 == v1)).
;   v0 == v1
; Context: While encoding a query
; @Pulse.Lib.Box.fst(125,2-125,21): check_return
; @Pulse.Lib.Box.fst(125,2-125,21): Tm_Return
; @Pulse.Lib.Box.fst(125,2-125,21): check_assert
; @Pulse.Lib.Box.fst(125,2-125,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(124,2-124,21): check_assert
; @Pulse.Lib.Box.fst(124,2-124,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(123,2-125,22): check_bind
; @Pulse.Lib.Box.fst(123,2-125,22): Tm_Bind
; @Pulse.Lib.Box.fst(123,2-125,22): check_bind
; @Pulse.Lib.Box.fst(123,2-125,22): Tm_Bind
; @Pulse.Lib.Box.fst(122,2-122,23): check_assert
; @Pulse.Lib.Box.fst(122,2-122,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(121,2-121,23): check_assert
; @Pulse.Lib.Box.fst(121,2-121,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(121,2-125,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.pts_to_injective_eq] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.Box.box @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5))))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5))))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x3 @x4)))
      ;; def=Pulse.Lib.Box.fst(114,33-119,24); use=Pulse.Lib.Box.fst(114,33-119,24)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(114,33-119,24); use=Pulse.Lib.Box.fst(114,33-119,24)
       (= @x3 @x4)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.pts_to_injective_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type0) (p: PulseCore.FractionalPermission.perm) (q: PulseCore.FractionalPermission.perm)
;   (v0: a) (v1: a) (r: Pulse.Lib.Box.box a) (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r)) (__: Prims.unit)
;   (__: Prims.squash (v0 == v1)) (__: Prims.unit) (__: Prims.squash (v0 == v1)).
;   v0 == v1
; Context: While encoding a query
; @Pulse.Lib.Box.fst(125,2-125,21): check_return
; @Pulse.Lib.Box.fst(125,2-125,21): Tm_Return
; @Pulse.Lib.Box.fst(125,2-125,21): check_assert
; @Pulse.Lib.Box.fst(125,2-125,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(124,2-124,21): check_assert
; @Pulse.Lib.Box.fst(124,2-124,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(123,2-125,22): check_bind
; @Pulse.Lib.Box.fst(123,2-125,22): Tm_Bind
; @Pulse.Lib.Box.fst(123,2-125,22): check_bind
; @Pulse.Lib.Box.fst(123,2-125,22): Tm_Bind
; @Pulse.Lib.Box.fst(122,2-122,23): check_assert
; @Pulse.Lib.Box.fst(122,2-122,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(121,2-121,23): check_assert
; @Pulse.Lib.Box.fst(121,2-121,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(121,2-125,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.pts_to_injective_eq] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.Box.box @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5))))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5))))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x3 @x4))
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x3 @x4)))
      ;; def=Pulse.Lib.Box.fst(114,33-119,24); use=Pulse.Lib.Box.fst(114,33-119,24)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(114,33-119,24); use=Pulse.Lib.Box.fst(114,33-119,24)
       (= @x3 @x4)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.pts_to_injective_eq, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0) (p: PulseCore.FractionalPermission.perm) (q: PulseCore.FractionalPermission.perm)
;   (v0: a) (v1: a) (r: Pulse.Lib.Box.box a) (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r)) (__: Prims.unit)
;   (__: Prims.squash (v0 == v1)).
;   Pulse.Lib.Reference.is_full_ref r.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(125,2-125,21): check_assert
; @Pulse.Lib.Box.fst(125,2-125,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(124,2-124,21): check_assert
; @Pulse.Lib.Box.fst(124,2-124,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(123,2-125,22): check_bind
; @Pulse.Lib.Box.fst(123,2-125,22): Tm_Bind
; @Pulse.Lib.Box.fst(123,2-125,22): check_bind
; @Pulse.Lib.Box.fst(123,2-125,22): Tm_Bind
; @Pulse.Lib.Box.fst(122,2-122,23): check_assert
; @Pulse.Lib.Box.fst(122,2-122,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(121,2-121,23): check_assert
; @Pulse.Lib.Box.fst(121,2-121,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(121,2-125,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.pts_to_injective_eq] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.Box.box @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5))))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5))))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x3 @x4)))
      ;; def=Pulse.Lib.Box.fst(26,19-125,15); use=Pulse.Lib.Box.fst(34,49-125,15)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(26,19-125,15); use=Pulse.Lib.Box.fst(34,49-125,15)
       (Valid
        ;; def=Pulse.Lib.Box.fst(26,19-125,15); use=Pulse.Lib.Box.fst(34,49-125,15)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.pts_to_injective_eq, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0) (p: PulseCore.FractionalPermission.perm) (q: PulseCore.FractionalPermission.perm)
;   (v0: a) (v1: a) (r: Pulse.Lib.Box.box a) (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r)) (__: Prims.unit)
;   (__: Prims.squash (v0 == v1)).
;   Pulse.Lib.Reference.is_full_ref r.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(124,2-124,21): check_assert
; @Pulse.Lib.Box.fst(124,2-124,21): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(123,2-125,22): check_bind
; @Pulse.Lib.Box.fst(123,2-125,22): Tm_Bind
; @Pulse.Lib.Box.fst(123,2-125,22): check_bind
; @Pulse.Lib.Box.fst(123,2-125,22): Tm_Bind
; @Pulse.Lib.Box.fst(122,2-122,23): check_assert
; @Pulse.Lib.Box.fst(122,2-122,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(121,2-121,23): check_assert
; @Pulse.Lib.Box.fst(121,2-121,23): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(121,2-125,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.pts_to_injective_eq] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.Box.box @x0))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5))))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5))))
       (HasType @x8 Prims.unit)
       (HasType @x9 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x3 @x4)))
      ;; def=Pulse.Lib.Box.fst(26,19-124,15); use=Pulse.Lib.Box.fst(34,49-124,15)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(26,19-124,15); use=Pulse.Lib.Box.fst(34,49-124,15)
       (Valid
        ;; def=Pulse.Lib.Box.fst(26,19-124,15); use=Pulse.Lib.Box.fst(34,49-124,15)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x5)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.pts_to_injective_eq, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Pulse.Lib.Box.is_null (Term Term) Term)
(declare-fun Tm_refine_b042cd6cb5572178d0f20e377be013ba (Term Term) Term)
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
; Equation for Pulse.Lib.Box.is_null
;;; Fact-ids: Name Pulse.Lib.Box.is_null; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(30,4-30,11); use=Pulse.Lib.Box.fst(30,4-30,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Box.is_null @x0 @x1)
     (Pulse.Lib.Reference.is_null U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x1)))
    :pattern ((Pulse.Lib.Box.is_null @x0 @x1))
    :qid equation_Pulse.Lib.Box.is_null))
  :named equation_Pulse.Lib.Box.is_null))
; haseq for Tm_refine_b042cd6cb5572178d0f20e377be013ba
;;; Fact-ids: Name Pulse.Lib.Box.is_null; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(35,29-35,56); use=Pulse.Lib.Box.fst(30,4-30,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b042cd6cb5572178d0f20e377be013ba @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b042cd6cb5572178d0f20e377be013ba @x0 @x1))))
    :qid haseqTm_refine_b042cd6cb5572178d0f20e377be013ba))
  :named haseqTm_refine_b042cd6cb5572178d0f20e377be013ba))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Box.is_null; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(35,29-35,56); use=Pulse.Lib.Box.fst(30,4-30,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b042cd6cb5572178d0f20e377be013ba @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.Box.fsti(35,36-35,55); use=Pulse.Lib.Box.fst(30,4-30,11)
      (iff
       ;; def=Pulse.Lib.Box.fsti(35,29-35,30); use=Pulse.Lib.Box.fst(30,4-30,11)
       (BoxBool_proj_0 @x1)
       ;; def=Pulse.Lib.Box.fsti(35,43-35,55); use=Pulse.Lib.Box.fst(30,4-30,11)
       (= @x2 (Pulse.Lib.Box.null @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b042cd6cb5572178d0f20e377be013ba @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b042cd6cb5572178d0f20e377be013ba))
  :named refinement_interpretation_Tm_refine_b042cd6cb5572178d0f20e377be013ba))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Box.is_null; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fsti(35,29-35,56); use=Pulse.Lib.Box.fst(30,4-30,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b042cd6cb5572178d0f20e377be013ba @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b042cd6cb5572178d0f20e377be013ba @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b042cd6cb5572178d0f20e377be013ba))
  :named refinement_kinding_Tm_refine_b042cd6cb5572178d0f20e377be013ba))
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
;;; Fact-ids: Name Pulse.Lib.Box.is_null; Namespace Pulse.Lib.Box
(assert
 (! ;; def=Pulse.Lib.Box.fst(30,4-30,11); use=Pulse.Lib.Box.fst(30,4-30,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.Lib.Box.box @x0)))
     (HasType (Pulse.Lib.Box.is_null @x0 @x1) (Tm_refine_b042cd6cb5572178d0f20e377be013ba @x1 @x0)))
    :pattern ((Pulse.Lib.Box.is_null @x0 @x1))
    :qid typing_Pulse.Lib.Box.is_null))
  :named typing_Pulse.Lib.Box.is_null))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.Box.box a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.unit)
;   (__: Prims.squash (Prims.op_Negation (Pulse.Lib.Reference.is_null r.r))).
;   Prims.op_Negation (Pulse.Lib.Box.is_null r)
; Context: While encoding a query
; @Pulse.Lib.Box.fst(144,2-144,22): check_return
; @Pulse.Lib.Box.fst(144,2-144,22): Tm_Return
; @Pulse.Lib.Box.fst(144,2-144,22): check_assert
; @Pulse.Lib.Box.fst(144,2-144,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(143,2-144,23): check_bind
; @Pulse.Lib.Box.fst(143,2-144,23): Tm_Bind
; @Pulse.Lib.Box.fst(143,2-144,23): check_bind
; @Pulse.Lib.Box.fst(143,2-144,23): Tm_Bind
; @Pulse.Lib.Box.fst(142,2-142,24): check_assert
; @Pulse.Lib.Box.fst(142,2-142,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(142,2-144,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.pts_to_not_null] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.Box.box @x0))
       (HasType @x3 @x0)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x2))))
       (HasType @x5 Prims.unit)
       (HasType
        @x6
        (Prims.squash
         (Prims.b2t
          (Prims.op_Negation
           (Pulse.Lib.Reference.is_null U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x2)))))))
      (or label_1 (not (BoxBool_proj_0 (Pulse.Lib.Box.is_null @x0 @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.pts_to_not_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.Box.box a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.unit)
;   (__: Prims.squash (Prims.op_Negation (Pulse.Lib.Reference.is_null r.r)))
;   (__: Prims.unit)
;   (__: Prims.squash (Prims.op_Negation (Pulse.Lib.Box.is_null r))).
;   Prims.op_Negation (Pulse.Lib.Box.is_null r)
; Context: While encoding a query
; @Pulse.Lib.Box.fst(144,2-144,22): check_return
; @Pulse.Lib.Box.fst(144,2-144,22): Tm_Return
; @Pulse.Lib.Box.fst(144,2-144,22): check_assert
; @Pulse.Lib.Box.fst(144,2-144,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(143,2-144,23): check_bind
; @Pulse.Lib.Box.fst(143,2-144,23): Tm_Bind
; @Pulse.Lib.Box.fst(143,2-144,23): check_bind
; @Pulse.Lib.Box.fst(143,2-144,23): Tm_Bind
; @Pulse.Lib.Box.fst(142,2-142,24): check_assert
; @Pulse.Lib.Box.fst(142,2-142,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(142,2-144,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.pts_to_not_null] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.Box.box @x0))
       (HasType @x3 @x0)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x2))))
       (HasType @x5 Prims.unit)
       (HasType
        @x6
        (Prims.squash
         (Prims.b2t
          (Prims.op_Negation
           (Pulse.Lib.Reference.is_null U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x2))))))
       (HasType @x7 Prims.unit)
       (HasType @x8 (Prims.squash (Prims.b2t (Prims.op_Negation (Pulse.Lib.Box.is_null @x0 @x2))))))
      (or label_1 (not (BoxBool_proj_0 (Pulse.Lib.Box.is_null @x0 @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.pts_to_not_null, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.Box.box a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.Reference.is_full_ref r.r))
;   (__: Prims.unit)
;   (__: Prims.squash (Prims.op_Negation (Pulse.Lib.Reference.is_null r.r))).
;   Pulse.Lib.Reference.is_full_ref r.r
; Context: While encoding a query
; @Pulse.Lib.Box.fst(144,2-144,22): check_assert
; @Pulse.Lib.Box.fst(144,2-144,22): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(143,2-144,23): check_bind
; @Pulse.Lib.Box.fst(143,2-144,23): Tm_Bind
; @Pulse.Lib.Box.fst(143,2-144,23): check_bind
; @Pulse.Lib.Box.fst(143,2-144,23): Tm_Bind
; @Pulse.Lib.Box.fst(142,2-142,24): check_assert
; @Pulse.Lib.Box.fst(142,2-142,24): Tm_ProofHintWithBinders
; @Pulse.Lib.Box.fst(142,2-144,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Box.pts_to_not_null] (...)’
(push) ;; push{0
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
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.Box.box @x0))
       (HasType @x3 @x0)
       (HasType
        @x4
        (Prims.squash
         (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x2))))
       (HasType @x5 Prims.unit)
       (HasType
        @x6
        (Prims.squash
         (Prims.b2t
          (Prims.op_Negation
           (Pulse.Lib.Reference.is_null U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x2)))))))
      ;; def=Pulse.Lib.Box.fst(26,19-144,16); use=Pulse.Lib.Box.fst(34,49-144,16)
      (or
       label_1
       ;; def=Pulse.Lib.Box.fst(26,19-144,16); use=Pulse.Lib.Box.fst(34,49-144,16)
       (Valid
        ;; def=Pulse.Lib.Box.fst(26,19-144,16); use=Pulse.Lib.Box.fst(34,49-144,16)
        (Pulse.Lib.Reference.is_full_ref U_zero @x0 (Pulse.Lib.Box.__proj__B__item__r @x0 @x2)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Box.pts_to_not_null, 3)
; STATUS: unsat
