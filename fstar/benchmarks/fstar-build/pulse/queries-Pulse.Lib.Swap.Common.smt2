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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Minus (Term) Term)
(declare-fun Prims.op_Minus@tok () Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Star@tok () Term)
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
; Constructor
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t (Term Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@d (Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l (Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n (Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l (Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.bezout (Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.bezout_prop (Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.bezout_prop_ (Term Term Term Term Term Term Term) Term)
; Constructor
(declare-fun Pulse.Lib.Swap.Spec.bezout_t () Term)
(declare-fun Pulse.Lib.Swap.Spec.mk_bezout (Term Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented (Fuel Term Term) Term)
; _: int -> int
(declare-fun Tm_arrow_35447810753695c4fe25c93af1251992 () Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_207024d2522be2ff59992eb07d6dc785 (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_763fc226cd7e5ac41e323fb686f29adf (Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_af3797429a736c08061ada639f6d2db9 (Term Term) Term)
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
(define-fun is-Pulse.Lib.Swap.Spec.Mkbezout_t ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 107)
  (=
   __@x0
   (Pulse.Lib.Swap.Spec.Mkbezout_t
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@d __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.mk_bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.mk_bezout @x0 @x1)
     (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((Pulse.Lib.Swap.Spec.mk_bezout @x0 @x1))
    :qid @fuel_correspondence_Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.mk_bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented (SFuel @u0) @x1 @x2)
     (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.int_multiply_cm; Namespace FStar.Algebra.CommMonoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Star@tok))
  :named @kick_partial_app_1dfe2940aab437e3a51b0ac4a69b8081))
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.CanonCommSemiring.int_cr; Namespace FStar.Tactics.CanonCommSemiring
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Minus@tok))
  :named @kick_partial_app_206d84fdcbc64b325239eb64c713a5eb))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.int_plus_cm; Namespace FStar.Algebra.CommMonoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_35447810753695c4fe25c93af1251992
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,14-526,28); use=Prims.fst(526,14-526,28)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_35447810753695c4fe25c93af1251992)
     (and
      ;; def=Prims.fst(526,14-526,28); use=Prims.fst(526,14-526,28)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (HasType (ApplyTT @x0 @x1) Prims.int))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_35447810753695c4fe25c93af1251992.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_35447810753695c4fe25c93af1251992))
    :qid Prims_interpretation_Tm_arrow_35447810753695c4fe25c93af1251992))
  :named Prims_interpretation_Tm_arrow_35447810753695c4fe25c93af1251992))
; interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623)
     (and
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
    :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
  :named Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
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
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 107 (Term_constr_id (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.Lib.Swap.Spec.Mkbezout_t))
  :named constructor_distinct_Pulse.Lib.Swap.Spec.Mkbezout_t))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (= 101 (Term_constr_id Pulse.Lib.Swap.Spec.bezout_t))
  :named constructor_distinct_Pulse.Lib.Swap.Spec.bezout_t))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
      Pulse.Lib.Swap.Spec.bezout_t)
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      (HasTypeFuel @u0 @x2 Prims.nat)
      (HasTypeFuel @u0 @x3 Prims.nat)
      (HasTypeFuel @u0 @x4 Prims.int)
      (HasTypeFuel @u0 @x5 Prims.int)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
       Pulse.Lib.Swap.Spec.bezout_t))
    :qid data_elim_Pulse.Lib.Swap.Spec.Mkbezout_t))
  :named data_elim_Pulse.Lib.Swap.Spec.Mkbezout_t))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      (HasTypeFuel @u0 @x2 Prims.nat)
      (HasTypeFuel @u0 @x3 Prims.nat)
      (HasTypeFuel @u0 @x4 Prims.int)
      (HasTypeFuel @u0 @x5 Prims.int))
     (HasTypeFuel
      @u0
      (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
      Pulse.Lib.Swap.Spec.bezout_t))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
       Pulse.Lib.Swap.Spec.bezout_t))
    :qid data_typing_intro_Pulse.Lib.Swap.Spec.Mkbezout_t@tok))
  :named data_typing_intro_Pulse.Lib.Swap.Spec.Mkbezout_t@tok))
; Equation for Pulse.Lib.Swap.Spec.bezout_prop'
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop'; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(80,4-80,16); use=Pulse.Lib.Swap.Spec.fst(80,4-80,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_and
      (Prims.l_and
       (Prims.eq2 U_zero Prims.int @x0 (Prims.op_Star @x2 @x3))
       (Prims.eq2 U_zero Prims.int @x1 (Prims.op_Star @x2 @x4)))
      (Prims.eq2
       U_zero
       Prims.int
       @x2
       (Prims.op_Addition (Prims.op_Star @x0 @x5) (Prims.op_Star @x1 @x6)))))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_Pulse.Lib.Swap.Spec.bezout_prop_))
  :named defn_equation_Pulse.Lib.Swap.Spec.bezout_prop_))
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
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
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
; Equation for Pulse.Lib.Swap.Spec.bezout
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(100,4-100,10); use=Pulse.Lib.Swap.Spec.fst(100,4-100,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Swap.Spec.bezout @x0 @x1) (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1))
    :pattern ((Pulse.Lib.Swap.Spec.bezout @x0 @x1))
    :qid equation_Pulse.Lib.Swap.Spec.bezout))
  :named equation_Pulse.Lib.Swap.Spec.bezout))
; Equation for Pulse.Lib.Swap.Spec.bezout_prop
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(93,4-93,15); use=Pulse.Lib.Swap.Spec.fst(93,4-93,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2)
     (Pulse.Lib.Swap.Spec.bezout_prop_
      @x0
      @x1
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Swap.Spec.bezout_prop))
  :named equation_Pulse.Lib.Swap.Spec.bezout_prop))
; Equation for Pulse.Lib.Swap.Spec.bezout_prop'
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop'; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(80,4-80,16); use=Pulse.Lib.Swap.Spec.fst(80,4-80,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6))
     ;; def=Pulse.Lib.Swap.Spec.fst(89,2-91,24); use=Pulse.Lib.Swap.Spec.fst(89,2-91,24)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(89,2-89,14); use=Pulse.Lib.Swap.Spec.fst(89,2-89,14)
      (= @x0 (Prims.op_Star @x2 @x3))
      ;; def=Pulse.Lib.Swap.Spec.fst(90,2-90,14); use=Pulse.Lib.Swap.Spec.fst(90,2-90,14)
      (= @x1 (Prims.op_Star @x2 @x4))
      ;; def=Pulse.Lib.Swap.Spec.fst(91,2-91,24); use=Pulse.Lib.Swap.Spec.fst(91,2-91,24)
      (= @x2 (Prims.op_Addition (Prims.op_Star @x0 @x5) (Prims.op_Star @x1 @x6)))))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_Pulse.Lib.Swap.Spec.bezout_prop_))
  :named equation_Pulse.Lib.Swap.Spec.bezout_prop_))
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
; Equation for fuel-instrumented recursive function: Pulse.Lib.Swap.Spec.mk_bezout
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.mk_bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 Prims.nat)
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(111,12-111,19)
      (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
     (=
      (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x2 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 (BoxInt 1) (BoxInt 0) (BoxInt 1) (BoxInt 0))
        (Pulse.Lib.Swap.Spec.Mkbezout_t
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x2 (Prims.op_Modulus @x1 @x2)))
         (Prims.op_Addition
          (Prims.op_Star
           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
            (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x2 (Prims.op_Modulus @x1 @x2)))
           (Prims.op_Division @x1 @x2))
          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
           (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x2 (Prims.op_Modulus @x1 @x2))))
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
          (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x2 (Prims.op_Modulus @x1 @x2)))
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
          (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x2 (Prims.op_Modulus @x1 @x2)))
         (Prims.op_Addition
          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
           (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x2 (Prims.op_Modulus @x1 @x2)))
          (Prims.op_Minus
           (Prims.op_Star
            (Prims.op_Division @x1 @x2)
            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
             (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x2 (Prims.op_Modulus @x1 @x2)))))))))))
    :weight 0
    :pattern ((Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Lib.Swap.Spec.bezout_t)
     (is-Pulse.Lib.Swap.Spec.Mkbezout_t @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Lib.Swap.Spec.bezout_t))
    :qid fuel_guarded_inversion_Pulse.Lib.Swap.Spec.bezout_t))
  :named fuel_guarded_inversion_Pulse.Lib.Swap.Spec.bezout_t))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; function token typing
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Addition@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x1) @x2) (Prims.op_Addition @x1 @x2))
       :pattern ((Prims.op_Addition @x1 @x2))
       :qid function_token_typing_Prims.op_Addition.1)))
    :pattern ((ApplyTT @x0 Prims.op_Addition@tok))
    :qid function_token_typing_Prims.op_Addition))
  :named function_token_typing_Prims.op_Addition))
; function token typing
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Minus@tok Tm_arrow_35447810753695c4fe25c93af1251992))
     ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
     (forall ((@x1 Term))
      (! (= (ApplyTT Prims.op_Minus@tok @x1) (Prims.op_Minus @x1))
       :pattern ((Prims.op_Minus @x1))
       :qid function_token_typing_Prims.op_Minus.1)))
    :pattern ((ApplyTT @x0 Prims.op_Minus@tok))
    :qid function_token_typing_Prims.op_Minus))
  :named function_token_typing_Prims.op_Minus))
; function token typing
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Star@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Star@tok @x1) @x2) (Prims.op_Star @x1 @x2))
       :pattern ((Prims.op_Star @x1 @x2))
       :qid function_token_typing_Prims.op_Star.1)))
    :pattern ((ApplyTT @x0 Prims.op_Star@tok))
    :qid function_token_typing_Prims.op_Star))
  :named function_token_typing_Prims.op_Star))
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
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
; haseq for Tm_refine_763fc226cd7e5ac41e323fb686f29adf
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(104,2-104,37); use=Pulse.Lib.Swap.Spec.fst(104,2-104,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Swap.Spec.bezout_t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1))))
    :qid haseqTm_refine_763fc226cd7e5ac41e323fb686f29adf))
  :named haseqTm_refine_763fc226cd7e5ac41e323fb686f29adf))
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
; haseq for Tm_refine_af3797429a736c08061ada639f6d2db9
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.mk_bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(110,7-110,19); use=Pulse.Lib.Swap.Spec.fst(110,7-110,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Pulse.Lib.Swap.Spec.bezout @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1))))
    :qid haseqTm_refine_af3797429a736c08061ada639f6d2db9))
  :named haseqTm_refine_af3797429a736c08061ada639f6d2db9))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (HasType Pulse.Lib.Swap.Spec.bezout_t (Tm_type U_zero))
  :named kinding_Pulse.Lib.Swap.Spec.bezout_t@tok))
; kinding_Tm_arrow_35447810753695c4fe25c93af1251992
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! (HasType Tm_arrow_35447810753695c4fe25c93af1251992 (Tm_type U_zero))
  :named kinding_Tm_arrow_35447810753695c4fe25c93af1251992))
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
; Lemma: Pulse.Lib.Swap.Spec.bezout_pos_le
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_pos_le; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1)))
     ;; def=Pulse.Lib.Swap.Spec.fst(262,2-262,25); use=Pulse.Lib.Swap.Spec.fst(262,2-262,25)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(262,3-262,11); use=Pulse.Lib.Swap.Spec.fst(262,3-262,11)
      (<= (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)) (BoxInt_proj_0 @x0))
      ;; def=Pulse.Lib.Swap.Spec.fst(262,15-262,24); use=Pulse.Lib.Swap.Spec.fst(262,15-262,24)
      (>
       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
       (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid lemma_Pulse.Lib.Swap.Spec.bezout_pos_le))
  :named lemma_Pulse.Lib.Swap.Spec.bezout_pos_le))
; Lemma: Pulse.Lib.Swap.Spec.bezout_q_eq
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_q_eq; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1)))
     ;; def=Pulse.Lib.Swap.Spec.fst(174,2-174,22); use=Pulse.Lib.Swap.Spec.fst(174,2-174,22)
     (=
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
      (Prims.op_Division @x0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))))
    :pattern
     ((Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
    :qid lemma_Pulse.Lib.Swap.Spec.bezout_q_eq))
  :named lemma_Pulse.Lib.Swap.Spec.bezout_q_eq))
; Lemma: Pulse.Lib.Swap.Spec.lemma_div_nat
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.lemma_div_nat; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
     ;; def=Pulse.Lib.Swap.Spec.fst(32,2-32,14); use=Pulse.Lib.Swap.Spec.fst(32,2-32,14)
     (>= (BoxInt_proj_0 (Prims.op_Division @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid lemma_Pulse.Lib.Swap.Spec.lemma_div_nat))
  :named lemma_Pulse.Lib.Swap.Spec.lemma_div_nat))
; Lemma: Pulse.Lib.Swap.Spec.lemma_mod_lt
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.lemma_mod_lt; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     ;; def=Pulse.Lib.Swap.Spec.fst(9,20-9,35); use=Pulse.Lib.Swap.Spec.fst(9,20-9,35)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(9,20-9,26); use=Pulse.Lib.Swap.Spec.fst(9,20-9,26)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (Prims.op_Modulus @x0 @x1)))
      ;; def=Pulse.Lib.Swap.Spec.fst(9,30-9,35); use=Pulse.Lib.Swap.Spec.fst(9,30-9,35)
      (< (BoxInt_proj_0 (Prims.op_Modulus @x0 @x1)) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid lemma_Pulse.Lib.Swap.Spec.lemma_mod_lt))
  :named lemma_Pulse.Lib.Swap.Spec.lemma_mod_lt))
; Lemma: Pulse.Lib.Swap.Spec.lemma_mul_nat_nat_is_nat
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.lemma_mul_nat_nat_is_nat; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
     ;; def=Pulse.Lib.Swap.Spec.fst(16,2-16,14); use=Pulse.Lib.Swap.Spec.fst(16,2-16,14)
     (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid lemma_Pulse.Lib.Swap.Spec.lemma_mul_nat_nat_is_nat))
  :named lemma_Pulse.Lib.Swap.Spec.lemma_mul_nat_nat_is_nat))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Division @x0 @x1) (BoxInt (div (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid primitive_Prims.op_Division))
  :named primitive_Prims.op_Division))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Modulus @x0 @x1) (BoxInt (mod (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid primitive_Prims.op_Modulus))
  :named primitive_Prims.op_Modulus))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Addition@tok) :named primitive_tot_fun_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Addition@tok @x0))
    :pattern ((ApplyTT Prims.op_Addition@tok @x0))
    :qid primitive_tot_fun_Prims.op_Addition.1))
  :named primitive_tot_fun_Prims.op_Addition.1))
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Minus@tok) :named primitive_tot_fun_Prims.op_Minus))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Star@tok) :named primitive_tot_fun_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Star@tok @x0))
    :pattern ((ApplyTT Prims.op_Star@tok @x0))
    :qid primitive_tot_fun_Prims.op_Star.1))
  :named primitive_tot_fun_Prims.op_Star.1))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(73,2-73,3); use=Pulse.Lib.Swap.Spec.fst(73,2-73,3)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@d @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@d))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@d))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(75,2-75,5); use=Pulse.Lib.Swap.Spec.fst(75,2-75,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(74,2-74,5); use=Pulse.Lib.Swap.Spec.fst(74,2-74,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(77,2-77,5); use=Pulse.Lib.Swap.Spec.fst(77,2-77,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(76,2-76,5); use=Pulse.Lib.Swap.Spec.fst(76,2-76,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@d (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@d))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@d))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n))
; refinement_interpretation
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! ;; def=Prims.fst(648,15-648,29); use=Prims.fst(648,15-648,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(648,22-648,28); use=Prims.fst(648,22-648,28)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
    :qid refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
  :named refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(104,2-104,37); use=Pulse.Lib.Swap.Spec.fst(104,2-104,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Swap.Spec.bezout_t)
      ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(104,17-104,34)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(104,17-104,34)
       (Pulse.Lib.Swap.Spec.bezout_prop @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_763fc226cd7e5ac41e323fb686f29adf))
  :named refinement_interpretation_Tm_refine_763fc226cd7e5ac41e323fb686f29adf))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.mk_bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(110,7-110,19); use=Pulse.Lib.Swap.Spec.fst(110,7-110,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af3797429a736c08061ada639f6d2db9 @x2 @x3))
     (HasTypeFuel @u0 @x1 (Pulse.Lib.Swap.Spec.bezout @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af3797429a736c08061ada639f6d2db9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_af3797429a736c08061ada639f6d2db9))
  :named refinement_interpretation_Tm_refine_af3797429a736c08061ada639f6d2db9))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(104,2-104,37); use=Pulse.Lib.Swap.Spec.fst(104,2-104,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_763fc226cd7e5ac41e323fb686f29adf))
  :named refinement_kinding_Tm_refine_763fc226cd7e5ac41e323fb686f29adf))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.mk_bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(110,7-110,19); use=Pulse.Lib.Swap.Spec.fst(110,7-110,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af3797429a736c08061ada639f6d2db9))
  :named refinement_kinding_Tm_refine_af3797429a736c08061ada639f6d2db9))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
      Pulse.Lib.Swap.Spec.bezout_t)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
       Pulse.Lib.Swap.Spec.bezout_t))
    :qid subterm_ordering_Pulse.Lib.Swap.Spec.Mkbezout_t))
  :named subterm_ordering_Pulse.Lib.Swap.Spec.Mkbezout_t))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1) (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Addition))
  :named token_correspondence_Prims.op_Addition))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (ApplyTT Prims.op_Minus@tok @x0) (Prims.op_Minus @x0))
    :pattern ((ApplyTT Prims.op_Minus@tok @x0))
    :qid token_correspondence_Prims.op_Minus))
  :named token_correspondence_Prims.op_Minus))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Star@tok @x0) @x1) (Prims.op_Star @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Star@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Star))
  :named token_correspondence_Prims.op_Star))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.mk_bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 Prims.nat)
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(111,12-111,19)
      (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
     (HasType
      (Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x1 @x2)
      (Tm_refine_af3797429a736c08061ada639f6d2db9 @x1 @x2)))
    :pattern ((Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Swap.Spec.mk_bezout.fuel_instrumented))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Division @x0 @x1) Prims.int))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid typing_Prims.op_Division))
  :named typing_Prims.op_Division))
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
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
; free var typing
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Modulus @x0 @x1) Prims.int))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid typing_Prims.op_Modulus))
  :named typing_Prims.op_Modulus))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(73,2-73,3); use=Pulse.Lib.Swap.Spec.fst(73,2-73,3)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0) Prims.pos))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(75,2-75,5); use=Pulse.Lib.Swap.Spec.fst(75,2-75,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x0) Prims.nat))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(74,2-74,5); use=Pulse.Lib.Swap.Spec.fst(74,2-74,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0) Prims.nat))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(77,2-77,5); use=Pulse.Lib.Swap.Spec.fst(77,2-77,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x0) Prims.int))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(76,2-76,5); use=Pulse.Lib.Swap.Spec.fst(76,2-76,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x0) Prims.int))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(100,4-100,10); use=Pulse.Lib.Swap.Spec.fst(100,4-100,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
     (HasType (Pulse.Lib.Swap.Spec.bezout @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Swap.Spec.bezout @x0 @x1))
    :qid typing_Pulse.Lib.Swap.Spec.bezout))
  :named typing_Pulse.Lib.Swap.Spec.bezout))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(93,4-93,15); use=Pulse.Lib.Swap.Spec.fst(93,4-93,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Pulse.Lib.Swap.Spec.bezout_t))
     (HasType (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Swap.Spec.bezout_prop))
  :named typing_Pulse.Lib.Swap.Spec.bezout_prop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop'; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(80,4-80,16); use=Pulse.Lib.Swap.Spec.fst(80,4-80,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.nat)
      (HasType @x4 Prims.nat)
      (HasType @x5 Prims.int)
      (HasType @x6 Prims.int))
     (HasType (Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6) Prims.prop))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.Lib.Swap.Spec.bezout_prop_))
  :named typing_Pulse.Lib.Swap.Spec.bezout_prop_))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.mk_bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(111,12-111,19)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x0))
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.nat))
     (HasType
      (Pulse.Lib.Swap.Spec.mk_bezout @x0 @x1)
      (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1)))
    :pattern ((Pulse.Lib.Swap.Spec.mk_bezout @x0 @x1))
    :qid typing_Pulse.Lib.Swap.Spec.mk_bezout))
  :named typing_Pulse.Lib.Swap.Spec.mk_bezout))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t) (__: FStar.SizeT.t).
;   FStar.SizeT.v l0 < FStar.SizeT.v n0 ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   ((Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d > 0 ==>
;     (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d >= 0)
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(16,18-19,3): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(17,12-17,13); use=Pulse.Lib.Swap.Common.fst(17,12-17,13)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0))))
      ;; def=Prims.fst(642,18-645,23); use=Prims.fst(642,18-645,23)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,41-18,50)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,41-18,50)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(18,21-18,30)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(18,21-18,30)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (>
         (BoxInt_proj_0
          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
         (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
        (or
         label_3
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>=
          (BoxInt_proj_0
           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
            (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
          (BoxInt_proj_0 (BoxInt 0)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Pulse.Lib.Reference.ref (Universe Term) Term)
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
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n0: FStar.SizeT.t)
;   (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (n: FStar.SizeT.t)
;   (l: FStar.SizeT.t).
;   FStar.SizeT.v l < FStar.SizeT.v n ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   (FStar.SizeT.v n >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n) ==> FStar.SizeT.v n > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l) ==> FStar.SizeT.v l < FStar.SizeT.v n)
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(24,20-31,22): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(24,12-30,6): invariant
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x6 (FStar.SizeT.t Dummy_value))
       (HasType @x7 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(28,13-28,14); use=Pulse.Lib.Swap.Common.fst(28,13-28,14)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x7)) (BoxInt_proj_0 (FStar.SizeT.v @x6))))
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,79)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x6)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
          (FStar.SizeT.fits (FStar.SizeT.v @x6))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_3
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x6)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
         (FStar.SizeT.fits (FStar.SizeT.v @x7)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
        (or
         label_4
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x7)) (BoxInt_proj_0 (FStar.SizeT.v @x6)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.SizeT.gt (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
(declare-fun Tm_refine_88d8ea78852f4a1221620757d8432af9 (Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
; haseq for Tm_refine_88d8ea78852f4a1221620757d8432af9
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,22-157,26); use=FStar.SizeT.fsti(157,22-157,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1))))
    :qid haseqTm_refine_88d8ea78852f4a1221620757d8432af9))
  :named haseqTm_refine_88d8ea78852f4a1221620757d8432af9))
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
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,22-157,26); use=FStar.SizeT.fsti(157,22-157,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=FStar.SizeT.fsti(159,21-159,37); use=FStar.SizeT.fsti(159,21-159,37)
      (= @x1 (Prims.op_GreaterThan (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_88d8ea78852f4a1221620757d8432af9))
  :named refinement_interpretation_Tm_refine_88d8ea78852f4a1221620757d8432af9))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,22-157,26); use=FStar.SizeT.fsti(157,22-157,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_88d8ea78852f4a1221620757d8432af9))
  :named refinement_kinding_Tm_refine_88d8ea78852f4a1221620757d8432af9))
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
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,4-157,6); use=FStar.SizeT.fsti(157,4-157,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.SizeT.t Dummy_value)) (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.gt @x0 @x1) (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1)))
    :pattern ((FStar.SizeT.gt @x0 @x1))
    :qid typing_FStar.SizeT.gt))
  :named typing_FStar.SizeT.gt))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
(declare-fun Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (= @x2 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; haseq for Tm_refine_55c877c60b1b27f37b7a49330dc65aa0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1))))
    :qid haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
(declare-fun Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named refinement_kinding_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.gt
        (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named refinement_interpretation_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; haseq for Tm_refine_9c99d91b32dc2b176d183a4467c57eb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1))))
    :qid haseqTm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named haseqTm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _}) (_n9: FStar.Ghost.erased FStar.SizeT.t)
;   (_l10: FStar.Ghost.erased FStar.SizeT.t)
;   (__:
;   Prims.squash (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v _l10)) (__anf0: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p __anf0 _l10)) (__: Prims.bool)
;   (__: Prims.squash (__ == FStar.SizeT.gt _l10 (FStar.SizeT.uint_to_t 0))).
;   FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;   (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;   (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,21-31,22): check_intro_with_pure
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_bind
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_while_condition
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x8 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x5 @x7))
       (HasType @x10 (FStar.SizeT.t Dummy_value))
       (HasType
        @x11
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x10
          (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))
       (HasType @x12 Prims.bool)
       (HasType @x13 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x12 @x7)))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (and
       ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
       (or
        label_1
        ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
        (<
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x6)))))
       ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
       (or
        label_2
        ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
        (=
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout
           (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x6))
           (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
(declare-fun Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (= @x2 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; haseq for Tm_refine_55c877c60b1b27f37b7a49330dc65aa0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1))))
    :qid haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
(declare-fun Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named refinement_kinding_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.gt
        (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named refinement_interpretation_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; haseq for Tm_refine_9c99d91b32dc2b176d183a4467c57eb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1))))
    :qid haseqTm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named haseqTm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _}) (_n9: FStar.Ghost.erased FStar.SizeT.t)
;   (_l10: FStar.Ghost.erased FStar.SizeT.t)
;   (__:
;   Prims.squash (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v _l10)) (__anf0: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p __anf0 _l10)) (__: Prims.bool)
;   (__: Prims.squash (__ == FStar.SizeT.gt _l10 (FStar.SizeT.uint_to_t 0))).
;   meas == FStar.SizeT.v _l10
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,21-31,22): check_intro_with_pure
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_bind
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_while_condition
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x8 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x5 @x7))
       (HasType @x10 (FStar.SizeT.t Dummy_value))
       (HasType
        @x11
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x10
          (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))
       (HasType @x12 Prims.bool)
       (HasType @x13 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x12 @x7)))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (or
       label_1
       ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
       (= @x5 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
(declare-fun Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (= @x2 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; haseq for Tm_refine_55c877c60b1b27f37b7a49330dc65aa0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1))))
    :qid haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
(declare-fun Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named refinement_kinding_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.gt
        (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named refinement_interpretation_Tm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; haseq for Tm_refine_9c99d91b32dc2b176d183a4467c57eb1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x0 @x1))))
    :qid haseqTm_refine_9c99d91b32dc2b176d183a4467c57eb1))
  :named haseqTm_refine_9c99d91b32dc2b176d183a4467c57eb1))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _}) (_n9: FStar.Ghost.erased FStar.SizeT.t)
;   (_l10: FStar.Ghost.erased FStar.SizeT.t)
;   (__:
;   Prims.squash (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v _l10)) (__anf0: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p __anf0 _l10)) (__: Prims.bool)
;   (__: Prims.squash (__ == FStar.SizeT.gt _l10 (FStar.SizeT.uint_to_t 0))).
;   __ == FStar.SizeT.gt _l10 (FStar.SizeT.uint_to_t 0)
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,21-31,22): check_intro_with_pure
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_bind
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): Tm_Return
; @Pulse.Lib.Swap.Common.fst(23,9-23,24): check_while_condition
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x6 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x8 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x5 @x7))
       (HasType @x10 (FStar.SizeT.t Dummy_value))
       (HasType
        @x11
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x10
          (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))
       (HasType @x12 Prims.bool)
       (HasType @x13 (Tm_refine_9c99d91b32dc2b176d183a4467c57eb1 @x12 @x7)))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (or
       label_1
       ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
       (=
        @x12
        (FStar.SizeT.gt
         (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)
         (FStar.SizeT.uint_to_t (BoxInt 0))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)).
;   FStar.SizeT.v l <> 0
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(35,13-35,23): check_return
; @Pulse.Lib.Swap.Common.fst(35,13-35,23): Tm_Return
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7))))))
      ;; def=FStar.SizeT.fsti(142,19-142,27); use=Pulse.Lib.Swap.Common.fst(35,16-35,19)
      (or
       label_1
       ;; def=FStar.SizeT.fsti(142,19-142,27); use=Pulse.Lib.Swap.Common.fst(35,16-35,19)
       (not (= (FStar.SizeT.v @x13) (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.SizeT.mod_spec (Term Term) Term)
(declare-fun FStar.SizeT.rem (Term Term) Term)
(declare-fun Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b () Term)
(declare-fun Tm_refine_839ce6d58012d733d9f3ff233d62acf0 () Term)
(declare-fun Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1 () Term)
(declare-fun Tm_refine_ce32fa128b1462de9e092637c8c505fc (Term Term) Term)
; Equation for FStar.SizeT.mod_spec
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,4-134,12); use=FStar.SizeT.fsti(134,4-134,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.SizeT.mod_spec @x0 @x1)
     (Prims.op_Subtraction @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)))
    :pattern ((FStar.SizeT.mod_spec @x0 @x1))
    :qid equation_FStar.SizeT.mod_spec))
  :named equation_FStar.SizeT.mod_spec))
; haseq for Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
; haseq for Tm_refine_839ce6d58012d733d9f3ff233d62acf0
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
   (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
  :named haseqTm_refine_839ce6d58012d733d9f3ff233d62acf0))
; haseq for Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; haseq for Tm_refine_ce32fa128b1462de9e092637c8c505fc
;;; Fact-ids: Name FStar.SizeT.rem; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(142,37-142,38); use=FStar.SizeT.fsti(142,37-142,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1))))
    :qid haseqTm_refine_ce32fa128b1462de9e092637c8c505fc))
  :named haseqTm_refine_ce32fa128b1462de9e092637c8c505fc))
; Lemma: Pulse.Lib.Swap.Spec.sz_rem_spec
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.sz_rem_spec; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.SizeT.t Dummy_value))
      (HasType @x1 (FStar.SizeT.t Dummy_value))
      ;; def=Pulse.Lib.Swap.Spec.fst(704,12-704,24); use=Pulse.Lib.Swap.Spec.fst(704,12-704,24)
      (> (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0))))
     ;; def=Pulse.Lib.Swap.Spec.fst(705,11-705,49); use=Pulse.Lib.Swap.Spec.fst(705,11-705,49)
     (=
      (FStar.SizeT.v (FStar.SizeT.rem @x0 @x1))
      (Prims.op_Modulus (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
    :pattern ((FStar.SizeT.rem @x0 @x1))
    :qid lemma_Pulse.Lib.Swap.Spec.sz_rem_spec))
  :named lemma_Pulse.Lib.Swap.Spec.sz_rem_spec))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,29-134,54); use=FStar.SizeT.fsti(134,29-134,54)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(134,36-134,42)
      (Valid
       ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(134,36-134,42)
       (FStar.SizeT.fits @x1))
      ;; def=FStar.SizeT.fsti(134,46-134,52); use=FStar.SizeT.fsti(134,46-134,52)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
    :qid refinement_interpretation_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
  :named refinement_interpretation_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(128,14-128,29); use=FStar.SizeT.fsti(128,14-128,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_839ce6d58012d733d9f3ff233d62acf0)
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(128,19-128,27); use=FStar.SizeT.fsti(128,19-128,27)
      (not (= (FStar.SizeT.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
    :qid refinement_interpretation_Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
  :named refinement_interpretation_Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,13-134,28); use=FStar.SizeT.fsti(134,13-134,28)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(134,20-134,26)
      (Valid
       ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(134,20-134,26)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
    :qid refinement_interpretation_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
  :named refinement_interpretation_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.rem; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(142,37-142,38); use=FStar.SizeT.fsti(142,37-142,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(144,21-144,47); use=FStar.SizeT.fsti(144,21-144,47)
      (= (FStar.SizeT.mod_spec (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)) (FStar.SizeT.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ce32fa128b1462de9e092637c8c505fc))
  :named refinement_interpretation_Tm_refine_ce32fa128b1462de9e092637c8c505fc))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_839ce6d58012d733d9f3ff233d62acf0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.rem; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(142,37-142,38); use=FStar.SizeT.fsti(142,37-142,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ce32fa128b1462de9e092637c8c505fc))
  :named refinement_kinding_Tm_refine_ce32fa128b1462de9e092637c8c505fc))
; free var typing
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,4-134,12); use=FStar.SizeT.fsti(134,4-134,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
      (HasType @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
     (HasType (FStar.SizeT.mod_spec @x0 @x1) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((FStar.SizeT.mod_spec @x0 @x1))
    :qid typing_FStar.SizeT.mod_spec))
  :named typing_FStar.SizeT.mod_spec))
; free var typing
;;; Fact-ids: Name FStar.SizeT.rem; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(142,4-142,7); use=FStar.SizeT.fsti(142,4-142,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.SizeT.t Dummy_value))
      (HasType @x1 Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
     (HasType (FStar.SizeT.rem @x0 @x1) (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1)))
    :pattern ((FStar.SizeT.rem @x0 @x1))
    :qid typing_FStar.SizeT.rem))
  :named typing_FStar.SizeT.rem))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))


; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit).
;   FStar.SizeT.v l' << meas
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit))
      (or
       label_1
       (Valid
        (Prims.precedes
         U_zero
         U_zero
         Tm_refine_7df43cb9feb536df62477b7b30ce1682
         Tm_refine_7df43cb9feb536df62477b7b30ce1682
         (FStar.SizeT.v @x15)
         @x5))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit).
;   FStar.SizeT.v l' < FStar.SizeT.v __l1011 /\
;   (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;   (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __l1011) (FStar.SizeT.v l')).d
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
      (and
       ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
       (or
        label_1
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
        (<
         (BoxInt_proj_0 (FStar.SizeT.v @x15))
         (BoxInt_proj_0
          (FStar.SizeT.v
           (FStar.Ghost.reveal
            U_zero
            (FStar.SizeT.t Dummy_value)
            (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7))))))
       ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
       (or
        label_2
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
        (=
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout
           (FStar.SizeT.v
            (FStar.Ghost.reveal
             U_zero
             (FStar.SizeT.t Dummy_value)
             (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))
           (FStar.SizeT.v @x15)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 8)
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

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))

; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: _: Prims.nat{FStar.SizeT.fits _}) (n: FStar.SizeT.t) (l: FStar.SizeT.t).
;   FStar.SizeT.v l < FStar.SizeT.v n ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   (FStar.SizeT.v n >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n) ==> FStar.SizeT.v n > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l) ==> FStar.SizeT.v l < FStar.SizeT.v n)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit)
       (HasType @x20 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x21 (FStar.SizeT.t Dummy_value))
       (HasType @x22 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(28,13-28,14); use=Pulse.Lib.Swap.Common.fst(28,13-28,14)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21))))
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,79)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
          (FStar.SizeT.fits (FStar.SizeT.v @x21))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_3
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
         (FStar.SizeT.fits (FStar.SizeT.v @x22)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
        (or
         label_4
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 9)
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

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))

; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: _: Prims.nat{FStar.SizeT.fits _}) (n: FStar.SizeT.t) (l: FStar.SizeT.t).
;   FStar.SizeT.v l < FStar.SizeT.v n ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   (FStar.SizeT.v n >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n) ==> FStar.SizeT.v n > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l) ==> FStar.SizeT.v l < FStar.SizeT.v n)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit)
       (HasType @x20 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x21 (FStar.SizeT.t Dummy_value))
       (HasType @x22 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(28,13-28,14); use=Pulse.Lib.Swap.Common.fst(28,13-28,14)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21))))
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,79)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
          (FStar.SizeT.fits (FStar.SizeT.v @x21))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_3
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
         (FStar.SizeT.fits (FStar.SizeT.v @x22)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
        (or
         label_4
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 10)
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

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))

; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: _: Prims.nat{FStar.SizeT.fits _}) (n: FStar.SizeT.t) (l: FStar.SizeT.t).
;   FStar.SizeT.v l < FStar.SizeT.v n ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   (FStar.SizeT.v n >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n) ==> FStar.SizeT.v n > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l) ==> FStar.SizeT.v l < FStar.SizeT.v n)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit)
       (HasType @x20 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x21 (FStar.SizeT.t Dummy_value))
       (HasType @x22 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(28,13-28,14); use=Pulse.Lib.Swap.Common.fst(28,13-28,14)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21))))
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,79)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
          (FStar.SizeT.fits (FStar.SizeT.v @x21))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_3
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
         (FStar.SizeT.fits (FStar.SizeT.v @x22)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
        (or
         label_4
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 11)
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

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))

; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: _: Prims.nat{FStar.SizeT.fits _}) (n: FStar.SizeT.t) (l: FStar.SizeT.t).
;   FStar.SizeT.v l < FStar.SizeT.v n ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   (FStar.SizeT.v n >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n) ==> FStar.SizeT.v n > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l) ==> FStar.SizeT.v l < FStar.SizeT.v n)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit)
       (HasType @x20 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x21 (FStar.SizeT.t Dummy_value))
       (HasType @x22 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(28,13-28,14); use=Pulse.Lib.Swap.Common.fst(28,13-28,14)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21))))
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,79)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
          (FStar.SizeT.fits (FStar.SizeT.v @x21))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_3
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
         (FStar.SizeT.fits (FStar.SizeT.v @x22)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
        (or
         label_4
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 12)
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

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))

; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: _: Prims.nat{FStar.SizeT.fits _}) (n: FStar.SizeT.t) (l: FStar.SizeT.t).
;   FStar.SizeT.v l < FStar.SizeT.v n ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   (FStar.SizeT.v n >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n) ==> FStar.SizeT.v n > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l) ==> FStar.SizeT.v l < FStar.SizeT.v n)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit)
       (HasType @x20 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x21 (FStar.SizeT.t Dummy_value))
       (HasType @x22 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(28,13-28,14); use=Pulse.Lib.Swap.Common.fst(28,13-28,14)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21))))
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,79)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
          (FStar.SizeT.fits (FStar.SizeT.v @x21))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_3
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
         (FStar.SizeT.fits (FStar.SizeT.v @x22)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
        (or
         label_4
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 13)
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

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))

; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: _: Prims.nat{FStar.SizeT.fits _}) (n: FStar.SizeT.t) (l: FStar.SizeT.t).
;   FStar.SizeT.v l < FStar.SizeT.v n ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   (FStar.SizeT.v n >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n) ==> FStar.SizeT.v n > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l) ==> FStar.SizeT.v l < FStar.SizeT.v n)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit)
       (HasType @x20 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x21 (FStar.SizeT.t Dummy_value))
       (HasType @x22 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(28,13-28,14); use=Pulse.Lib.Swap.Common.fst(28,13-28,14)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21))))
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,79)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,21-29,30)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,31-29,40)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,62-29,70)
          (FStar.SizeT.fits (FStar.SizeT.v @x21))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_3
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x21)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,71-29,79)
         (FStar.SizeT.fits (FStar.SizeT.v @x22)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
        (or
         label_4
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,48-29,61)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x22)) (BoxInt_proj_0 (FStar.SizeT.v @x21)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 14)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))




(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))

(declare-fun Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
  :named refinement_kinding_Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (=
       (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x2)
       (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
  :named refinement_interpretation_Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
; haseq for Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x0 @x1))))
    :qid haseqTm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
  :named haseqTm_refine_b73c529c5ba2dcace9ccfe34753c8e55))


; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (___25: FStar.Ghost.erased (_: Prims.nat{FStar.SizeT.fits _}))
;   (__: Prims.squash (___25 << meas)) (_n27: FStar.Ghost.erased FStar.SizeT.t)
;   (_l28: FStar.Ghost.erased FStar.SizeT.t)
;   (__:
;   Prims.squash (FStar.SizeT.v _l28 < FStar.SizeT.v _n27 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n27) (FStar.SizeT.v _l28)).d))
;   (__: Prims.squash (___25 == FStar.SizeT.v _l28)).
;   FStar.SizeT.v _l28 << meas
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term)
      (@x23 Term)
      (@x24 Term)
      (@x25 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit)
       (HasType @x20 (FStar.Ghost.erased U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
       (HasType
        @x21
        (Prims.squash
         (Prims.precedes
          U_zero
          U_zero
          Tm_refine_7df43cb9feb536df62477b7b30ce1682
          Tm_refine_7df43cb9feb536df62477b7b30ce1682
          (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x20)
          @x5)))
       (HasType @x22 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x23 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x24 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x23 @x22 @x0 @x1))
       (HasType @x25 (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x20 @x23)))
      (or
       label_1
       (Valid
        (Prims.precedes
         U_zero
         U_zero
         Tm_refine_7df43cb9feb536df62477b7b30ce1682
         Tm_refine_7df43cb9feb536df62477b7b30ce1682
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x23))
         @x5))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 15)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
(declare-fun Tm_refine_2e49a3137da2c663b4f8201de54fdd33 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_kinding_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       @x2
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named refinement_interpretation_Tm_refine_2e49a3137da2c663b4f8201de54fdd33))
; haseq for Tm_refine_2e49a3137da2c663b4f8201de54fdd33
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x0 @x1))))
    :qid haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
  :named haseqTm_refine_2e49a3137da2c663b4f8201de54fdd33))
(declare-fun Tm_refine_563582b2dd858b0d7c520dbe30f7e66c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_kinding_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool true)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x2)))
    :qid refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named refinement_interpretation_Tm_refine_563582b2dd858b0d7c520dbe30f7e66c))
; haseq for Tm_refine_563582b2dd858b0d7c520dbe30f7e66c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x0))))
    :qid haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
  :named haseqTm_refine_563582b2dd858b0d7c520dbe30f7e66c))
(declare-fun Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_kinding_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
      (=
       @x2
       (FStar.SizeT.rem
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named refinement_interpretation_Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
; haseq for Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-35,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x0 @x1 @x2))))
    :qid haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))
  :named haseqTm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523))




(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))

(declare-fun Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
  :named refinement_kinding_Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (=
       (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x2)
       (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
  :named refinement_interpretation_Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
; haseq for Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x0 @x1))))
    :qid haseqTm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
  :named haseqTm_refine_b73c529c5ba2dcace9ccfe34753c8e55))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (meas: _: Prims.nat{FStar.SizeT.fits _})
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (meas == FStar.SizeT.v __l1011))
;   (__: Prims.squash (true == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0))) (n: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p n __n910)) (l: FStar.SizeT.t)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p l __l1011)) (l': FStar.SizeT.t)
;   (__: Prims.squash (l' == FStar.SizeT.rem __n910 __l1011)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (___25: FStar.Ghost.erased (_: Prims.nat{FStar.SizeT.fits _}))
;   (__: Prims.squash (___25 << meas)) (_n27: FStar.Ghost.erased FStar.SizeT.t)
;   (_l28: FStar.Ghost.erased FStar.SizeT.t)
;   (__:
;   Prims.squash (FStar.SizeT.v _l28 < FStar.SizeT.v _n27 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n27) (FStar.SizeT.v _l28)).d))
;   (__: Prims.squash (___25 == FStar.SizeT.v _l28)).
;   FStar.SizeT.v _l28 < FStar.SizeT.v _n27 /\
;   (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;   (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n27) (FStar.SizeT.v _l28)).d
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): check_return
; @Pulse.Lib.Swap.Common.fst(38,4-38,6): Tm_Return
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(37,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(36,4-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(34,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(33,16-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(32,3-38,6): check_while_body
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term)
      (@x23 Term)
      (@x24 Term)
      (@x25 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType
        @x6
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x8 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x7 @x6 @x0 @x1))
       (HasType @x9 (Tm_refine_2e49a3137da2c663b4f8201de54fdd33 @x5 @x7))
       (HasType @x10 (Tm_refine_563582b2dd858b0d7c520dbe30f7e66c @x7))
       (HasType @x11 (FStar.SizeT.t Dummy_value))
       (HasType
        @x12
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x11
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x6)))))
       (HasType @x13 (FStar.SizeT.t Dummy_value))
       (HasType
        @x14
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x13
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x15 (FStar.SizeT.t Dummy_value))
       (HasType @x16 (Tm_refine_a4e7e1bf8ef8a8b2ae1a1ac32b463523 @x15 @x6 @x7))
       (HasType @x17 Prims.unit)
       (HasType @x18 Prims.unit)
       (HasType @x19 Prims.unit)
       (HasType @x20 (FStar.Ghost.erased U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
       (HasType
        @x21
        (Prims.squash
         (Prims.precedes
          U_zero
          U_zero
          Tm_refine_7df43cb9feb536df62477b7b30ce1682
          Tm_refine_7df43cb9feb536df62477b7b30ce1682
          (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x20)
          @x5)))
       (HasType @x22 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x23 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x24 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x23 @x22 @x0 @x1))
       (HasType @x25 (Tm_refine_b73c529c5ba2dcace9ccfe34753c8e55 @x20 @x23)))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
      (and
       ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
       (or
        label_1
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
        (<
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x23)))
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x22)))))
       ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
       (or
        label_2
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
        (=
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout
           (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x22))
           (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x23))))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 16)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n0: FStar.SizeT.t)
;   (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (pl: Pulse.Lib.Reference.ref FStar.SizeT.t).
;   FStar.SizeT.v l0 < FStar.SizeT.v n0
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
      (or
       label_1
       ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,22-31,22)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 17)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
(declare-fun Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (= @x2 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; haseq for Tm_refine_55c877c60b1b27f37b7a49330dc65aa0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1))))
    :qid haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; Encoding query formula : forall (n0: FStar.SizeT.t)
;   (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit)
;   (__: _: Prims.nat{FStar.SizeT.fits _})
;   (_n9: FStar.Ghost.erased FStar.SizeT.t)
;   (_l10: FStar.Ghost.erased FStar.SizeT.t).
;   (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 ==>
;     (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;     (FStar.SizeT.v _n9 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v _n9) ==> FStar.SizeT.v _n9 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v _l10) ==> FStar.SizeT.v _l10 < FStar.SizeT.v _n9)) /\
;   (forall (__:
;       Prims.squash (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d))
;       (__: Prims.squash (__ == FStar.SizeT.v _l10)).
;       FStar.SizeT.fits 0)
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,21-31,22): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
        (<
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
        (and
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
            (FStar.SizeT.fits (FStar.SizeT.v @x0))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_1
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
           (FStar.SizeT.fits (FStar.SizeT.v @x1)))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
          (or
           label_2
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
           (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>=
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
            (FStar.SizeT.fits
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (>
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
           (FStar.SizeT.fits
            (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8))))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
          (or
           label_4
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
           (<
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))))))
       (forall ((@x9 Term) (@x10 Term))
        (! (implies
          (and
           (HasType @x9 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x8 @x7 @x0 @x1))
           (HasType @x10 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x6 @x8)))
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
          (or
           label_5
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
            (FStar.SizeT.fits (BoxInt 0)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 18)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
(declare-fun Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (= @x2 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; haseq for Tm_refine_55c877c60b1b27f37b7a49330dc65aa0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1))))
    :qid haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; Encoding query formula : forall (n0: FStar.SizeT.t)
;   (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit)
;   (__: _: Prims.nat{FStar.SizeT.fits _})
;   (_n9: FStar.Ghost.erased FStar.SizeT.t)
;   (_l10: FStar.Ghost.erased FStar.SizeT.t).
;   (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 ==>
;     (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;     (FStar.SizeT.v _n9 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v _n9) ==> FStar.SizeT.v _n9 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v _l10) ==> FStar.SizeT.v _l10 < FStar.SizeT.v _n9)) /\
;   (forall (__:
;       Prims.squash (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d))
;       (__: Prims.squash (__ == FStar.SizeT.v _l10)).
;       FStar.SizeT.fits 0)
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,21-31,22): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
        (<
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
        (and
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
            (FStar.SizeT.fits (FStar.SizeT.v @x0))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_1
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
           (FStar.SizeT.fits (FStar.SizeT.v @x1)))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
          (or
           label_2
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
           (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>=
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
            (FStar.SizeT.fits
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (>
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
           (FStar.SizeT.fits
            (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8))))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
          (or
           label_4
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
           (<
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))))))
       (forall ((@x9 Term) (@x10 Term))
        (! (implies
          (and
           (HasType @x9 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x8 @x7 @x0 @x1))
           (HasType @x10 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x6 @x8)))
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
          (or
           label_5
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
            (FStar.SizeT.fits (BoxInt 0)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 19)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
(declare-fun Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (= @x2 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; haseq for Tm_refine_55c877c60b1b27f37b7a49330dc65aa0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1))))
    :qid haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; Encoding query formula : forall (n0: FStar.SizeT.t)
;   (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit)
;   (__: _: Prims.nat{FStar.SizeT.fits _})
;   (_n9: FStar.Ghost.erased FStar.SizeT.t)
;   (_l10: FStar.Ghost.erased FStar.SizeT.t).
;   (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 ==>
;     (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;     (FStar.SizeT.v _n9 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v _n9) ==> FStar.SizeT.v _n9 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v _l10) ==> FStar.SizeT.v _l10 < FStar.SizeT.v _n9)) /\
;   (forall (__:
;       Prims.squash (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d))
;       (__: Prims.squash (__ == FStar.SizeT.v _l10)).
;       FStar.SizeT.fits 0)
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,21-31,22): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
        (<
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
        (and
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
            (FStar.SizeT.fits (FStar.SizeT.v @x0))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_1
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
           (FStar.SizeT.fits (FStar.SizeT.v @x1)))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
          (or
           label_2
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
           (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>=
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
            (FStar.SizeT.fits
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (>
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
           (FStar.SizeT.fits
            (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8))))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
          (or
           label_4
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
           (<
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))))))
       (forall ((@x9 Term) (@x10 Term))
        (! (implies
          (and
           (HasType @x9 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x8 @x7 @x0 @x1))
           (HasType @x10 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x6 @x8)))
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
          (or
           label_5
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
            (FStar.SizeT.fits (BoxInt 0)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 20)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
(declare-fun Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (= @x2 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; haseq for Tm_refine_55c877c60b1b27f37b7a49330dc65aa0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1))))
    :qid haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; Encoding query formula : forall (n0: FStar.SizeT.t)
;   (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit)
;   (__: _: Prims.nat{FStar.SizeT.fits _})
;   (_n9: FStar.Ghost.erased FStar.SizeT.t)
;   (_l10: FStar.Ghost.erased FStar.SizeT.t).
;   (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 ==>
;     (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;     (FStar.SizeT.v _n9 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v _n9) ==> FStar.SizeT.v _n9 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v _l10) ==> FStar.SizeT.v _l10 < FStar.SizeT.v _n9)) /\
;   (forall (__:
;       Prims.squash (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d))
;       (__: Prims.squash (__ == FStar.SizeT.v _l10)).
;       FStar.SizeT.fits 0)
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,21-31,22): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
        (<
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
        (and
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
            (FStar.SizeT.fits (FStar.SizeT.v @x0))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_1
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
           (FStar.SizeT.fits (FStar.SizeT.v @x1)))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
          (or
           label_2
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
           (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>=
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
            (FStar.SizeT.fits
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (>
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
           (FStar.SizeT.fits
            (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8))))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
          (or
           label_4
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
           (<
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))))))
       (forall ((@x9 Term) (@x10 Term))
        (! (implies
          (and
           (HasType @x9 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x8 @x7 @x0 @x1))
           (HasType @x10 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x6 @x8)))
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
          (or
           label_5
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
            (FStar.SizeT.fits (BoxInt 0)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 21)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_kinding_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (<
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))
       (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))))
      ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3))
         (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named refinement_interpretation_Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
; haseq for Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
  :named haseqTm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56))
(declare-fun Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_kinding_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
      (= @x2 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named refinement_interpretation_Tm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; haseq for Tm_refine_55c877c60b1b27f37b7a49330dc65aa0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(25,4-31,22); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x0 @x1))))
    :qid haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
  :named haseqTm_refine_55c877c60b1b27f37b7a49330dc65aa0))
; Encoding query formula : forall (n0: FStar.SizeT.t)
;   (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit)
;   (__: _: Prims.nat{FStar.SizeT.fits _})
;   (_n9: FStar.Ghost.erased FStar.SizeT.t)
;   (_l10: FStar.Ghost.erased FStar.SizeT.t).
;   (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 ==>
;     (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;     (FStar.SizeT.v _n9 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v _n9) ==> FStar.SizeT.v _n9 > 0) /\
;     (FStar.SizeT.fits (FStar.SizeT.v _l10) ==> FStar.SizeT.v _l10 < FStar.SizeT.v _n9)) /\
;   (forall (__:
;       Prims.squash (FStar.SizeT.v _l10 < FStar.SizeT.v _n9 /\
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v _n9) (FStar.SizeT.v _l10)).d))
;       (__: Prims.squash (__ == FStar.SizeT.v _l10)).
;       FStar.SizeT.fits 0)
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(23,21-31,22): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): while loop
; @Pulse.Lib.Swap.Common.fst(23,2-39,3): Tm_ForwardJumpLabel
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
       (HasType @x7 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x8 (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Common.fst(24,22-31,22); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
        (<
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
         (BoxInt_proj_0 (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
        (and
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,25-29,29)
            (FStar.SizeT.fits (FStar.SizeT.v @x0))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_1
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(29,35-29,39)
           (FStar.SizeT.fits (FStar.SizeT.v @x1)))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
          (or
           label_2
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,11-29,20)
           (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
          (and
           ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
           (>=
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(24,20-31,22)
            (FStar.SizeT.fits
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))))
          ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
          (or
           label_3
           ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
           (>
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7)))
            (BoxInt_proj_0 (BoxInt 0)))))
         (implies
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(25,4-31,22)
           (FStar.SizeT.fits
            (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8))))
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
          (or
           label_4
           ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(29,52-29,61)
           (<
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x8)))
            (BoxInt_proj_0
             (FStar.SizeT.v (FStar.Ghost.reveal U_zero (FStar.SizeT.t Dummy_value) @x7))))))))
       (forall ((@x9 Term) (@x10 Term))
        (! (implies
          (and
           (HasType @x9 (Tm_refine_3a1b0ee8f67ec4b19c7a426eb69ceb56 @x8 @x7 @x0 @x1))
           (HasType @x10 (Tm_refine_55c877c60b1b27f37b7a49330dc65aa0 @x6 @x8)))
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
          (or
           label_5
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
            (FStar.SizeT.fits (BoxInt 0)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 22)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))

(declare-fun Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x2)
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; haseq for Tm_refine_6b9edda65f6f71e9ec984b45d75141c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1))))
    :qid haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
(declare-fun Tm_refine_4fa51d25acb6410a16828a60719eea4f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool false)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2)))
    :qid refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; haseq for Tm_refine_4fa51d25acb6410a16828a60719eea4f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0))))
    :qid haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit) (___9: FStar.Ghost.erased (_: Prims.nat{FStar.SizeT.fits _}))
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (___9 == FStar.SizeT.v __l1011))
;   (__: Prims.squash (false == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0)))
;   (res: FStar.SizeT.t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p res __n910)).
;   FStar.SizeT.v l0 < FStar.SizeT.v n0 /\
;   FStar.SizeT.v __n910 == (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): check_return
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): Tm_Return
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x8
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x9 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x8 @x7 @x0 @x1))
       (HasType @x10 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x6 @x8))
       (HasType @x11 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x8))
       (HasType @x12 (FStar.SizeT.t Dummy_value))
       (HasType
        @x13
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x12
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7))))))
      ;; def=Pulse.Lib.Swap.Common.fst(17,9-31,22); use=Pulse.Lib.Swap.Common.fst(17,7-40,13)
      (and
       ;; def=Pulse.Lib.Swap.Common.fst(17,9-17,21); use=Pulse.Lib.Swap.Common.fst(17,7-17,21)
       (or
        label_1
        ;; def=Pulse.Lib.Swap.Common.fst(17,9-17,21); use=Pulse.Lib.Swap.Common.fst(17,7-17,21)
        (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0))))
       ;; def=Pulse.Lib.Swap.Common.fst(18,37-31,22); use=Pulse.Lib.Swap.Common.fst(18,7-40,13)
       (or
        label_2
        ;; def=Pulse.Lib.Swap.Common.fst(18,37-31,22); use=Pulse.Lib.Swap.Common.fst(18,7-40,13)
        (=
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 23)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))

(declare-fun Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x2)
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; haseq for Tm_refine_6b9edda65f6f71e9ec984b45d75141c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1))))
    :qid haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
(declare-fun Tm_refine_4fa51d25acb6410a16828a60719eea4f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool false)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2)))
    :qid refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; haseq for Tm_refine_4fa51d25acb6410a16828a60719eea4f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0))))
    :qid haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit) (___9: FStar.Ghost.erased (_: Prims.nat{FStar.SizeT.fits _}))
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (___9 == FStar.SizeT.v __l1011))
;   (__: Prims.squash (false == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0)))
;   (res: FStar.SizeT.t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p res __n910))
;   (__: FStar.SizeT.t).
;   FStar.SizeT.v l0 < FStar.SizeT.v n0 ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   ((Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d > 0 ==>
;     (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d >= 0)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): check_return
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): Tm_Return
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x8
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x9 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x8 @x7 @x0 @x1))
       (HasType @x10 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x6 @x8))
       (HasType @x11 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x8))
       (HasType @x12 (FStar.SizeT.t Dummy_value))
       (HasType
        @x13
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x12
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x14 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(17,12-17,13); use=Pulse.Lib.Swap.Common.fst(17,12-17,13)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0))))
      ;; def=Prims.fst(642,18-645,23); use=Prims.fst(642,18-645,23)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,41-18,50)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,41-18,50)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(18,21-18,30)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(18,21-18,30)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (>
         (BoxInt_proj_0
          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
         (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
        (or
         label_3
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>=
          (BoxInt_proj_0
           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
            (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
          (BoxInt_proj_0 (BoxInt 0)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 24)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))

(declare-fun Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x2)
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; haseq for Tm_refine_6b9edda65f6f71e9ec984b45d75141c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1))))
    :qid haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
(declare-fun Tm_refine_4fa51d25acb6410a16828a60719eea4f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool false)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2)))
    :qid refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; haseq for Tm_refine_4fa51d25acb6410a16828a60719eea4f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0))))
    :qid haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit) (___9: FStar.Ghost.erased (_: Prims.nat{FStar.SizeT.fits _}))
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (___9 == FStar.SizeT.v __l1011))
;   (__: Prims.squash (false == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0)))
;   (res: FStar.SizeT.t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p res __n910))
;   (__: FStar.SizeT.t).
;   FStar.SizeT.v l0 < FStar.SizeT.v n0 ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   ((Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d > 0 ==>
;     (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d >= 0)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): check_return
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): Tm_Return
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x8
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x9 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x8 @x7 @x0 @x1))
       (HasType @x10 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x6 @x8))
       (HasType @x11 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x8))
       (HasType @x12 (FStar.SizeT.t Dummy_value))
       (HasType
        @x13
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x12
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x14 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(17,12-17,13); use=Pulse.Lib.Swap.Common.fst(17,12-17,13)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0))))
      ;; def=Prims.fst(642,18-645,23); use=Prims.fst(642,18-645,23)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,41-18,50)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,41-18,50)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(18,21-18,30)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(18,21-18,30)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (>
         (BoxInt_proj_0
          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
         (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
        (or
         label_3
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>=
          (BoxInt_proj_0
           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
            (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
          (BoxInt_proj_0 (BoxInt 0)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 25)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))

(declare-fun Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x2)
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; haseq for Tm_refine_6b9edda65f6f71e9ec984b45d75141c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1))))
    :qid haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
(declare-fun Tm_refine_4fa51d25acb6410a16828a60719eea4f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool false)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2)))
    :qid refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; haseq for Tm_refine_4fa51d25acb6410a16828a60719eea4f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0))))
    :qid haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit) (___9: FStar.Ghost.erased (_: Prims.nat{FStar.SizeT.fits _}))
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (___9 == FStar.SizeT.v __l1011))
;   (__: Prims.squash (false == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0)))
;   (res: FStar.SizeT.t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p res __n910))
;   (__: FStar.SizeT.t).
;   FStar.SizeT.v l0 < FStar.SizeT.v n0 ==>
;   (FStar.SizeT.v n0 >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v n0) ==> FStar.SizeT.v n0 > 0) /\
;   (FStar.SizeT.fits (FStar.SizeT.v l0) ==> FStar.SizeT.v l0 < FStar.SizeT.v n0) /\
;   ((Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d > 0 ==>
;     (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d >= 0)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): check_return
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): Tm_Return
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x8
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x9 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x8 @x7 @x0 @x1))
       (HasType @x10 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x6 @x8))
       (HasType @x11 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x8))
       (HasType @x12 (FStar.SizeT.t Dummy_value))
       (HasType
        @x13
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x12
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x14 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.Swap.Common.fst(17,12-17,13); use=Pulse.Lib.Swap.Common.fst(17,12-17,13)
       (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0))))
      ;; def=Prims.fst(642,18-645,23); use=Prims.fst(642,18-645,23)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
        (and
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
         (Valid
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,31-18,40)
          (FStar.SizeT.fits (FStar.SizeT.v @x0))))
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (or
         label_1
         ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
         (> (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,41-18,50)
        (Valid
         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(18,41-18,50)
         (FStar.SizeT.fits (FStar.SizeT.v @x1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(18,21-18,30)
        (or
         label_2
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Common.fst(18,21-18,30)
         (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
        (>
         (BoxInt_proj_0
          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
           (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
         (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
        (or
         label_3
         ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
         (>=
          (BoxInt_proj_0
           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
            (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
          (BoxInt_proj_0 (BoxInt 0)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 26)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f68910c48fb087bdb81c2805357c594d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_kinding_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (<
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))
       (BoxInt_proj_0
        (FStar.SizeT.v
         (FStar.Ghost.reveal
          U_zero
          (FStar.SizeT.t Dummy_value)
          (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))))
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3)))
         (FStar.SizeT.v
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
  :named refinement_interpretation_Tm_refine_f68910c48fb087bdb81c2805357c594d))
; haseq for Tm_refine_f68910c48fb087bdb81c2805357c594d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f68910c48fb087bdb81c2805357c594d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f68910c48fb087bdb81c2805357c594d))
  :named haseqTm_refine_f68910c48fb087bdb81c2805357c594d))

(declare-fun Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_kinding_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (FStar.Ghost.reveal U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682 @x2)
       (FStar.SizeT.v
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named refinement_interpretation_Tm_refine_6b9edda65f6f71e9ec984b45d75141c5))
; haseq for Tm_refine_6b9edda65f6f71e9ec984b45d75141c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x0 @x1))))
    :qid haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
  :named haseqTm_refine_6b9edda65f6f71e9ec984b45d75141c5))
(declare-fun Tm_refine_4fa51d25acb6410a16828a60719eea4f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_kinding_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
      (=
       (BoxBool false)
       (FStar.SizeT.gt
        (FStar.Ghost.reveal
         U_zero
         (FStar.SizeT.t Dummy_value)
         (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x2))
        (FStar.SizeT.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x2)))
    :qid refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named refinement_interpretation_Tm_refine_4fa51d25acb6410a16828a60719eea4f))
; haseq for Tm_refine_4fa51d25acb6410a16828a60719eea4f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(23,21-31,22); use=Pulse.Lib.Swap.Common.fst(23,9-31,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x0))))
    :qid haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
  :named haseqTm_refine_4fa51d25acb6410a16828a60719eea4f))
(declare-fun Tm_refine_318eccb0c151f0f6cb5cae0687d1f415 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(17,9-18,49); use=Pulse.Lib.Swap.Common.fst(17,7-18,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_318eccb0c151f0f6cb5cae0687d1f415 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_318eccb0c151f0f6cb5cae0687d1f415 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_318eccb0c151f0f6cb5cae0687d1f415))
  :named refinement_kinding_Tm_refine_318eccb0c151f0f6cb5cae0687d1f415))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(17,9-18,49); use=Pulse.Lib.Swap.Common.fst(17,7-18,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_318eccb0c151f0f6cb5cae0687d1f415 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(17,9-17,21); use=Pulse.Lib.Swap.Common.fst(17,7-17,21)
      (< (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.SizeT.v @x3)))
      ;; def=Pulse.Lib.Swap.Common.fst(18,9-18,49); use=Pulse.Lib.Swap.Common.fst(18,7-18,53)
      (=
       (FStar.SizeT.v @x4)
       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
        (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x3) (FStar.SizeT.v @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_318eccb0c151f0f6cb5cae0687d1f415 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_318eccb0c151f0f6cb5cae0687d1f415))
  :named refinement_interpretation_Tm_refine_318eccb0c151f0f6cb5cae0687d1f415))
; haseq for Tm_refine_318eccb0c151f0f6cb5cae0687d1f415
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(17,9-18,49); use=Pulse.Lib.Swap.Common.fst(17,7-18,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_318eccb0c151f0f6cb5cae0687d1f415 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_318eccb0c151f0f6cb5cae0687d1f415 @x0 @x1 @x2))))
    :qid haseqTm_refine_318eccb0c151f0f6cb5cae0687d1f415))
  :named haseqTm_refine_318eccb0c151f0f6cb5cae0687d1f415))
; Encoding query formula : forall (n0: FStar.SizeT.t) (l0: FStar.SizeT.t)
;   (__: Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0))
;   (pn: Pulse.Lib.Reference.ref FStar.SizeT.t) (pl: Pulse.Lib.Reference.ref FStar.SizeT.t)
;   (__: Prims.unit) (___9: FStar.Ghost.erased (_: Prims.nat{FStar.SizeT.fits _}))
;   (__n910: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__l1011: FStar.Ghost.erased (FStar.Ghost.erased FStar.SizeT.t))
;   (__:
;   Prims.squash (FStar.SizeT.v __l1011 < FStar.SizeT.v __n910 /\
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d ==
;       (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v __n910) (FStar.SizeT.v __l1011)).d))
;   (__: Prims.squash (___9 == FStar.SizeT.v __l1011))
;   (__: Prims.squash (false == FStar.SizeT.gt __l1011 (FStar.SizeT.uint_to_t 0)))
;   (res: FStar.SizeT.t) (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p res __n910))
;   (__: FStar.SizeT.t)
;   (__:
;   Prims.squash (FStar.SizeT.v l0 < FStar.SizeT.v n0 /\
;       FStar.SizeT.v __ == (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d)).
;   FStar.SizeT.v l0 < FStar.SizeT.v n0 /\
;   FStar.SizeT.v __ == (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v n0) (FStar.SizeT.v l0)).d
; Context: While encoding a query
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): check_return
; @Pulse.Lib.Swap.Common.fst(41,2-41,5): Tm_Return
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): check_tot_bind
; @Pulse.Lib.Swap.Common.fst(39,4-41,5): Tm_TotBind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): check_bind
; @Pulse.Lib.Swap.Common.fst(23,2-41,5): Tm_Bind
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(21,18-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): check_withlocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_WithLocal
; @Pulse.Lib.Swap.Common.fst(20,1-41,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Swap.Common.gcd] (...)’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType
        @x2
        (Prims.squash (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))))
       (HasType @x3 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x4 (Pulse.Lib.Reference.ref U_zero (FStar.SizeT.t Dummy_value)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
       (HasType
        @x7
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType
        @x8
        (FStar.Ghost.erased U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value))))
       (HasType @x9 (Tm_refine_f68910c48fb087bdb81c2805357c594d @x8 @x7 @x0 @x1))
       (HasType @x10 (Tm_refine_6b9edda65f6f71e9ec984b45d75141c5 @x6 @x8))
       (HasType @x11 (Tm_refine_4fa51d25acb6410a16828a60719eea4f @x8))
       (HasType @x12 (FStar.SizeT.t Dummy_value))
       (HasType
        @x13
        (Prims.squash
         (Pulse.Lib.Core.rewrites_to_p
          U_zero
          (FStar.SizeT.t Dummy_value)
          @x12
          (FStar.Ghost.reveal
           U_zero
           (FStar.SizeT.t Dummy_value)
           (FStar.Ghost.reveal U_zero (FStar.Ghost.erased U_zero (FStar.SizeT.t Dummy_value)) @x7)))))
       (HasType @x14 (FStar.SizeT.t Dummy_value))
       (HasType @x15 (Tm_refine_318eccb0c151f0f6cb5cae0687d1f415 @x1 @x0 @x14)))
      ;; def=Pulse.Lib.Swap.Common.fst(17,9-18,49); use=Pulse.Lib.Swap.Common.fst(17,7-18,53)
      (and
       ;; def=Pulse.Lib.Swap.Common.fst(17,9-17,21); use=Pulse.Lib.Swap.Common.fst(17,7-17,21)
       (or
        label_1
        ;; def=Pulse.Lib.Swap.Common.fst(17,9-17,21); use=Pulse.Lib.Swap.Common.fst(17,7-17,21)
        (< (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (FStar.SizeT.v @x0))))
       ;; def=Pulse.Lib.Swap.Common.fst(18,9-18,49); use=Pulse.Lib.Swap.Common.fst(18,7-18,53)
       (or
        label_2
        ;; def=Pulse.Lib.Swap.Common.fst(18,9-18,49); use=Pulse.Lib.Swap.Common.fst(18,7-18,53)
        (=
         (FStar.SizeT.v @x14)
         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
          (Pulse.Lib.Swap.Spec.mk_bezout (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Common.gcd, 27)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.SizeT.add (Term Term) Term)
(declare-fun FStar.SizeT.gte (Term Term) Term)
(declare-fun FStar.SizeT.sub (Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.jump (Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.jump@tok () Term)
(declare-fun Pulse.Lib.Swap.Spec.nat_up_to (Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; n: Prims.pos -> l: Prims.nat -> x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2 () Term)
(declare-fun Tm_refine_7345e45a081c530b535520410af62181 (Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d0e26b5396345241439382488d6d50cb (Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f448e14e94546108c9b377f649f2a36b (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Swap.Spec.jump@tok))
  :named @kick_partial_app_ada738780ea127968515eeccddea1553))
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
; interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(192,6-195,20); use=Pulse.Lib.Swap.Spec.fst(192,6-195,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(192,6-195,20); use=Pulse.Lib.Swap.Spec.fst(192,6-195,20)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.pos)
          (HasType @x2 Prims.nat)
          (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Swap.Spec.fst(192,6-195,20); use=Pulse.Lib.Swap.Spec.fst(192,6-195,20)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.pos) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2.2))))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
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
; Equation for Pulse.Lib.Swap.Spec.jump
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2) (Prims.op_Modulus (Prims.op_Addition @x2 @x1) @x0))
    :pattern ((Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Swap.Spec.jump))
  :named equation_Pulse.Lib.Swap.Spec.jump))
; Equation for Pulse.Lib.Swap.Spec.nat_up_to
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.nat_up_to; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(189,4-189,13); use=Pulse.Lib.Swap.Spec.fst(189,4-189,13)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
    :pattern ((Pulse.Lib.Swap.Spec.nat_up_to @x0))
    :qid equation_Pulse.Lib.Swap.Spec.nat_up_to))
  :named equation_Pulse.Lib.Swap.Spec.nat_up_to))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.Swap.Spec.jump@tok Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
     ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2) @x3)
        (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x3))
       :pattern ((Pulse.Lib.Swap.Spec.jump @x1 @x2 @x3))
       :qid function_token_typing_Pulse.Lib.Swap.Spec.jump.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Swap.Spec.jump@tok))
    :qid function_token_typing_Pulse.Lib.Swap.Spec.jump))
  :named function_token_typing_Pulse.Lib.Swap.Spec.jump))
; haseq for Tm_refine_7345e45a081c530b535520410af62181
;;; Fact-ids: Name FStar.SizeT.add; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(115,24-115,25); use=FStar.SizeT.fsti(115,24-115,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1))))
    :qid haseqTm_refine_7345e45a081c530b535520410af62181))
  :named haseqTm_refine_7345e45a081c530b535520410af62181))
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
; haseq for Tm_refine_d0e26b5396345241439382488d6d50cb
;;; Fact-ids: Name FStar.SizeT.sub; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(119,24-119,25); use=FStar.SizeT.fsti(119,24-119,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1))))
    :qid haseqTm_refine_d0e26b5396345241439382488d6d50cb))
  :named haseqTm_refine_d0e26b5396345241439382488d6d50cb))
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
; haseq for Tm_refine_f448e14e94546108c9b377f649f2a36b
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,23-162,27); use=FStar.SizeT.fsti(162,23-162,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1))))
    :qid haseqTm_refine_f448e14e94546108c9b377f649f2a36b))
  :named haseqTm_refine_f448e14e94546108c9b377f649f2a36b))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (HasType Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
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
;;; Fact-ids: Name FStar.SizeT.add; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(115,24-115,25); use=FStar.SizeT.fsti(115,24-115,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7345e45a081c530b535520410af62181 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(117,21-117,37); use=FStar.SizeT.fsti(117,21-117,37)
      (= (FStar.SizeT.v @x1) (Prims.op_Addition (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7345e45a081c530b535520410af62181 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7345e45a081c530b535520410af62181))
  :named refinement_interpretation_Tm_refine_7345e45a081c530b535520410af62181))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.sub; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(119,24-119,25); use=FStar.SizeT.fsti(119,24-119,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d0e26b5396345241439382488d6d50cb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(121,21-121,37); use=FStar.SizeT.fsti(121,21-121,37)
      (= (FStar.SizeT.v @x1) (Prims.op_Subtraction (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d0e26b5396345241439382488d6d50cb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_d0e26b5396345241439382488d6d50cb))
  :named refinement_interpretation_Tm_refine_d0e26b5396345241439382488d6d50cb))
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
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,23-162,27); use=FStar.SizeT.fsti(162,23-162,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f448e14e94546108c9b377f649f2a36b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=FStar.SizeT.fsti(164,21-164,38); use=FStar.SizeT.fsti(164,21-164,38)
      (= @x1 (Prims.op_GreaterThanOrEqual (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f448e14e94546108c9b377f649f2a36b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f448e14e94546108c9b377f649f2a36b))
  :named refinement_interpretation_Tm_refine_f448e14e94546108c9b377f649f2a36b))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.add; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(115,24-115,25); use=FStar.SizeT.fsti(115,24-115,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7345e45a081c530b535520410af62181))
  :named refinement_kinding_Tm_refine_7345e45a081c530b535520410af62181))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.sub; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(119,24-119,25); use=FStar.SizeT.fsti(119,24-119,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d0e26b5396345241439382488d6d50cb))
  :named refinement_kinding_Tm_refine_d0e26b5396345241439382488d6d50cb))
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
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,23-162,27); use=FStar.SizeT.fsti(162,23-162,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f448e14e94546108c9b377f649f2a36b))
  :named refinement_kinding_Tm_refine_f448e14e94546108c9b377f649f2a36b))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x2)
     (Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x2))
    :qid token_correspondence_Pulse.Lib.Swap.Spec.jump))
  :named token_correspondence_Pulse.Lib.Swap.Spec.jump))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.SizeT.add; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(115,4-115,7); use=FStar.SizeT.fsti(115,4-115,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(116,12-116,30); use=FStar.SizeT.fsti(116,12-116,30)
      (Valid
       ;; def=FStar.SizeT.fsti(116,12-116,30); use=FStar.SizeT.fsti(116,12-116,30)
       (FStar.SizeT.fits (Prims.op_Addition (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
      (HasType @x0 (FStar.SizeT.t Dummy_value))
      (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.add @x0 @x1) (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1)))
    :pattern ((FStar.SizeT.add @x0 @x1))
    :qid typing_FStar.SizeT.add))
  :named typing_FStar.SizeT.add))
; free var typing
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,4-162,7); use=FStar.SizeT.fsti(162,4-162,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.SizeT.t Dummy_value)) (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.gte @x0 @x1) (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1)))
    :pattern ((FStar.SizeT.gte @x0 @x1))
    :qid typing_FStar.SizeT.gte))
  :named typing_FStar.SizeT.gte))
; free var typing
;;; Fact-ids: Name FStar.SizeT.sub; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(119,4-119,7); use=FStar.SizeT.fsti(119,4-119,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(120,12-120,24); use=FStar.SizeT.fsti(120,12-120,24)
      (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (FStar.SizeT.v @x1)))
      (HasType @x0 (FStar.SizeT.t Dummy_value))
      (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.sub @x0 @x1) (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1)))
    :pattern ((FStar.SizeT.sub @x0 @x1))
    :qid typing_FStar.SizeT.sub))
  :named typing_FStar.SizeT.sub))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
     (HasType (Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2) (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
    :pattern ((Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Swap.Spec.jump))
  :named typing_Pulse.Lib.Swap.Spec.jump))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.nat_up_to; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(189,4-189,13); use=Pulse.Lib.Swap.Spec.fst(189,4-189,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (Pulse.Lib.Swap.Spec.nat_up_to @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Swap.Spec.nat_up_to @x0))
    :qid typing_Pulse.Lib.Swap.Spec.nat_up_to))
  :named typing_Pulse.Lib.Swap.Spec.nat_up_to))
(push) ;; push{1
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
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
(declare-fun Tm_refine_273afe635552b228025514aa1e65d6db (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(48,13-53,3); use=Pulse.Lib.Swap.Common.fst(48,13-53,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_273afe635552b228025514aa1e65d6db @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_273afe635552b228025514aa1e65d6db @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_273afe635552b228025514aa1e65d6db))
  :named refinement_kinding_Tm_refine_273afe635552b228025514aa1e65d6db))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(48,13-53,3); use=Pulse.Lib.Swap.Common.fst(48,13-53,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_273afe635552b228025514aa1e65d6db @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Common.fst(49,6-49,23); use=Pulse.Lib.Swap.Common.fst(49,6-49,23)
      (< (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.SizeT.v @x3)))
      ;; def=Pulse.Lib.Swap.Common.fst(50,6-50,23); use=Pulse.Lib.Swap.Common.fst(50,6-50,23)
      (< (BoxInt_proj_0 (FStar.SizeT.v @x3)) (BoxInt_proj_0 (FStar.SizeT.v @x4)))
      ;; def=Pulse.Lib.Swap.Common.fst(51,6-51,25); use=Pulse.Lib.Swap.Common.fst(51,6-51,25)
      (<= (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.SizeT.v @x5)))
      ;; def=Pulse.Lib.Swap.Common.fst(52,6-52,24); use=Pulse.Lib.Swap.Common.fst(52,6-52,24)
      (< (BoxInt_proj_0 (FStar.SizeT.v @x5)) (BoxInt_proj_0 (FStar.SizeT.v @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_273afe635552b228025514aa1e65d6db @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_273afe635552b228025514aa1e65d6db))
  :named refinement_interpretation_Tm_refine_273afe635552b228025514aa1e65d6db))
; haseq for Tm_refine_273afe635552b228025514aa1e65d6db
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(48,13-53,3); use=Pulse.Lib.Swap.Common.fst(48,13-53,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_273afe635552b228025514aa1e65d6db @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_273afe635552b228025514aa1e65d6db @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_273afe635552b228025514aa1e65d6db))
  :named haseqTm_refine_273afe635552b228025514aa1e65d6db))
(declare-fun Tm_refine_3b2317595f640e8f569c4d95ffd89347 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3b2317595f640e8f569c4d95ffd89347 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3b2317595f640e8f569c4d95ffd89347 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3b2317595f640e8f569c4d95ffd89347))
  :named refinement_kinding_Tm_refine_3b2317595f640e8f569c4d95ffd89347))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3b2317595f640e8f569c4d95ffd89347 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=Pulse.Lib.Swap.Common.fst(55,6-55,98); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
      (=
       (FStar.SizeT.v @x1)
       (Prims.op_Addition
        (FStar.SizeT.v @x2)
        (Pulse.Lib.Swap.Spec.jump
         (Prims.op_Subtraction (FStar.SizeT.v @x3) (FStar.SizeT.v @x2))
         (Prims.op_Subtraction (FStar.SizeT.v @x4) (FStar.SizeT.v @x2))
         (Prims.op_Subtraction (FStar.SizeT.v @x5) (FStar.SizeT.v @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3b2317595f640e8f569c4d95ffd89347 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3b2317595f640e8f569c4d95ffd89347))
  :named refinement_interpretation_Tm_refine_3b2317595f640e8f569c4d95ffd89347))
; haseq for Tm_refine_3b2317595f640e8f569c4d95ffd89347
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3b2317595f640e8f569c4d95ffd89347 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3b2317595f640e8f569c4d95ffd89347 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3b2317595f640e8f569c4d95ffd89347))
  :named haseqTm_refine_3b2317595f640e8f569c4d95ffd89347))

; Encoding query formula : forall (lb: FStar.SizeT.t)
;   (rb: FStar.SizeT.t)
;   (mb: FStar.SizeT.t)
;   (idx: FStar.SizeT.t)
;   (_:
;   Prims.squash (FStar.SizeT.v lb < FStar.SizeT.v mb /\ FStar.SizeT.v mb < FStar.SizeT.v rb /\
;       FStar.SizeT.v lb <= FStar.SizeT.v idx /\ FStar.SizeT.v idx < FStar.SizeT.v rb)).
;   (forall (idx': FStar.SizeT.t) (pure_result: Prims.nat).
;       FStar.SizeT.fits pure_result ==>
;       FStar.SizeT.v idx' == pure_result ==>
;       (forall (return_val: Prims.nat).
;           return_val == FStar.SizeT.v idx' ==>
;           FStar.SizeT.v idx' == return_val ==>
;           (forall (pure_result: Prims.nat).
;               FStar.SizeT.fits pure_result ==>
;               FStar.SizeT.v lb == pure_result ==>
;               (forall (return_val: Prims.nat).
;                   return_val == FStar.SizeT.v lb ==>
;                   FStar.SizeT.v lb == return_val ==>
;                   (forall (pure_result: Prims.nat).
;                       FStar.SizeT.fits pure_result ==>
;                       FStar.SizeT.v rb == pure_result ==>
;                       (forall (return_val: Prims.nat).
;                           return_val == FStar.SizeT.v rb ==>
;                           FStar.SizeT.v rb == return_val ==>
;                           (forall (pure_result: Prims.nat).
;                               FStar.SizeT.fits pure_result ==>
;                               FStar.SizeT.v lb == pure_result ==>
;                               (forall (return_val: Prims.nat).
;                                   return_val == FStar.SizeT.v lb ==>
;                                   FStar.SizeT.v lb == return_val ==>
;                                   (forall (any_result: Prims.int).
;                                       FStar.SizeT.v rb - FStar.SizeT.v lb == any_result ==>
;                                       FStar.SizeT.v rb - FStar.SizeT.v lb > 0 /\
;                                       (forall (return_val: Prims.pos).
;                                           return_val == FStar.SizeT.v rb - FStar.SizeT.v lb ==>
;                                           FStar.SizeT.v rb - FStar.SizeT.v lb == return_val ==>
;                                           (forall (pure_result: Prims.nat).
;                                               FStar.SizeT.fits pure_result ==>
;                                               FStar.SizeT.v mb == pure_result ==>
;                                               (forall (return_val: Prims.nat).
;                                                   return_val == FStar.SizeT.v mb ==>
;                                                   FStar.SizeT.v mb == return_val ==>
;                                                   (forall (pure_result: Prims.nat).
;                                                       FStar.SizeT.fits pure_result ==>
;                                                       FStar.SizeT.v lb == pure_result ==>
;                                                       (forall (return_val: Prims.nat).
;                                                           return_val == FStar.SizeT.v lb ==>
;                                                           FStar.SizeT.v lb == return_val ==>
;                                                           (forall (any_result: Prims.int).
;                                                               FStar.SizeT.v mb - FStar.SizeT.v lb ==
;                                                               any_result ==>
;                                                               FStar.SizeT.v mb - FStar.SizeT.v lb >=
;                                                               0 /\
;                                                               (forall (return_val: Prims.nat).
;                                                                   return_val ==
;                                                                   FStar.SizeT.v mb -
;                                                                   FStar.SizeT.v lb ==>
;                                                                   FStar.SizeT.v mb -
;                                                                   FStar.SizeT.v lb ==
;                                                                   return_val ==>
;                                                                   (forall (pure_result: Prims.nat).
;                                                                       FStar.SizeT.fits pure_result ==>
;                                                                       FStar.SizeT.v idx ==
;                                                                       pure_result ==>
;                                                                       (forall (return_val:
;                                                                           Prims.nat).
;                                                                           return_val ==
;                                                                           FStar.SizeT.v idx ==>
;                                                                           FStar.SizeT.v idx ==
;                                                                           return_val ==>
;                                                                           (forall (pure_result:
;                                                                               Prims.nat).
;                                                                               FStar.SizeT.fits pure_result
;                                                                                ==>
;                                                                               FStar.SizeT.v lb ==
;                                                                               pure_result ==>
;                                                                               (forall (return_val:
;                                                                                   Prims.nat).
;                                                                                   return_val ==
;                                                                                   FStar.SizeT.v lb ==>
;                                                                                   FStar.SizeT.v lb ==
;                                                                                   return_val ==>
;                                                                                   (forall (any_result:
;                                                                                       Prims.int).
;                                                                                       FStar.SizeT.v idx
;                                                                                        -
;                                                                                       FStar.SizeT.v lb
;                                                                                        ==
;                                                                                       any_result ==>
;                                                                                       FStar.SizeT.v idx
;                                                                                        -
;                                                                                       FStar.SizeT.v lb
;                                                                                        >=
;                                                                                       0 /\
;                                                                                       FStar.SizeT.v idx
;                                                                                        -
;                                                                                       FStar.SizeT.v lb
;                                                                                        <
;                                                                                       FStar.SizeT.v rb
;                                                                                        -
;                                                                                       FStar.SizeT.v lb
;                                                                                       ))))))))))))))
;                           ))))))) /\
;   (forall (pure_result: Prims.nat).
;       FStar.SizeT.fits pure_result ==>
;       FStar.SizeT.v rb == pure_result ==>
;       (forall (return_val: Prims.nat).
;           return_val == FStar.SizeT.v rb ==>
;           FStar.SizeT.v rb == return_val ==>
;           (forall (pure_result: Prims.nat).
;               FStar.SizeT.fits pure_result ==>
;               FStar.SizeT.v lb == pure_result ==>
;               (forall (return_val: Prims.nat).
;                   return_val == FStar.SizeT.v lb ==>
;                   FStar.SizeT.v lb == return_val ==>
;                   (forall (any_result: Prims.int).
;                       FStar.SizeT.v rb - FStar.SizeT.v lb == any_result ==>
;                       FStar.SizeT.v rb - FStar.SizeT.v lb > 0 /\
;                       (forall (return_val: Prims.pos).
;                           return_val == FStar.SizeT.v rb - FStar.SizeT.v lb ==>
;                           FStar.SizeT.v rb - FStar.SizeT.v lb == return_val ==>
;                           (forall (pure_result: Prims.nat).
;                               FStar.SizeT.fits pure_result ==>
;                               FStar.SizeT.v mb == pure_result ==>
;                               (forall (return_val: Prims.nat).
;                                   return_val == FStar.SizeT.v mb ==>
;                                   FStar.SizeT.v mb == return_val ==>
;                                   (forall (pure_result: Prims.nat).
;                                       FStar.SizeT.fits pure_result ==>
;                                       FStar.SizeT.v lb == pure_result ==>
;                                       (forall (return_val: Prims.nat).
;                                           return_val == FStar.SizeT.v lb ==>
;                                           FStar.SizeT.v lb == return_val ==>
;                                           (forall (any_result: Prims.int).
;                                               FStar.SizeT.v mb - FStar.SizeT.v lb == any_result ==>
;                                               FStar.SizeT.v mb - FStar.SizeT.v lb >= 0 /\
;                                               (forall (return_val: Prims.nat).
;                                                   return_val == FStar.SizeT.v mb - FStar.SizeT.v lb ==>
;                                                   FStar.SizeT.v mb - FStar.SizeT.v lb == return_val ==>
;                                                   FStar.SizeT.v mb - FStar.SizeT.v lb <
;                                                   FStar.SizeT.v rb - FStar.SizeT.v lb /\
;                                                   (forall (any_result: Prims.unit)
;                                                       (pure_result: Prims.nat).
;                                                       FStar.SizeT.fits pure_result ==>
;                                                       FStar.SizeT.v idx == pure_result ==>
;                                                       (forall (return_val: Prims.nat).
;                                                           return_val == FStar.SizeT.v idx ==>
;                                                           FStar.SizeT.v idx == return_val ==>
;                                                           (forall (pure_result: Prims.nat).
;                                                               FStar.SizeT.fits pure_result ==>
;                                                               FStar.SizeT.v lb == pure_result ==>
;                                                               (forall (return_val: Prims.nat).
;                                                                   return_val == FStar.SizeT.v lb ==>
;                                                                   FStar.SizeT.v lb == return_val ==>
;                                                                   (forall (any_result: Prims.int).
;                                                                       FStar.SizeT.v idx -
;                                                                       FStar.SizeT.v lb ==
;                                                                       any_result ==>
;                                                                       FStar.SizeT.v idx -
;                                                                       FStar.SizeT.v lb >=
;                                                                       0 /\
;                                                                       FStar.SizeT.v idx -
;                                                                       FStar.SizeT.v lb <
;                                                                       FStar.SizeT.v rb -
;                                                                       FStar.SizeT.v lb /\
;                                                                       (forall (return_val:
;                                                                           Pulse.Lib.Swap.Spec.nat_up_to
;                                                                             (FStar.SizeT.v rb -
;                                                                               FStar.SizeT.v lb)).
;                                                                           return_val ==
;                                                                           FStar.SizeT.v idx -
;                                                                           FStar.SizeT.v lb ==>
;                                                                           FStar.SizeT.v idx -
;                                                                           FStar.SizeT.v lb ==
;                                                                           return_val ==>
;                                                                           (forall (pure_result:
;                                                                               Prims.unit).
;                                                                               Pulse.Lib.Swap.Spec.jump
;                                                                                 (FStar.SizeT.v rb -
;                                                                                   FStar.SizeT.v lb)
;                                                                                 (FStar.SizeT.v mb -
;                                                                                   FStar.SizeT.v lb)
;                                                                                 (FStar.SizeT.v idx -
;                                                                                   FStar.SizeT.v lb) ==
;                                                                               (match
;                                                                                   FStar.SizeT.v idx -
;                                                                                   FStar.SizeT.v lb +
;                                                                                   (FStar.SizeT.v mb -
;                                                                                   FStar.SizeT.v lb) >=
;                                                                                   FStar.SizeT.v rb -
;                                                                                   FStar.SizeT.v lb
;                                                                                 with
;                                                                                 | true ->
;                                                                                   FStar.SizeT.v idx -
;                                                                                   FStar.SizeT.v lb -
;                                                                                   (FStar.SizeT.v rb -
;                                                                                   FStar.SizeT.v lb -
;                                                                                   (FStar.SizeT.v mb -
;                                                                                   FStar.SizeT.v lb))
;                                                                                 | _ ->
;                                                                                   FStar.SizeT.v idx -
;                                                                                   FStar.SizeT.v lb +
;                                                                                   (FStar.SizeT.v mb -
;                                                                                   FStar.SizeT.v lb)) ==>
;                                                                               FStar.SizeT.v rb >=
;                                                                               FStar.SizeT.v mb /\
;                                                                               (forall (pure_result:
;                                                                                   FStar.SizeT.t).
;                                                                                   FStar.SizeT.v pure_result
;                                                                                    ==
;                                                                                   FStar.SizeT.v rb -
;                                                                                   FStar.SizeT.v mb ==>
;                                                                                   FStar.SizeT.sub rb
;                                                                                     mb ==
;                                                                                   pure_result ==>
;                                                                                   (forall (idx':
;                                                                                       FStar.SizeT.t)
;                                                                                       (pure_result:
;                                                                                       Prims.nat).
;                                                                                       FStar.SizeT.fits
;                                                                                         pure_result ==>
;                                                                                       FStar.SizeT.v idx'
;                                                                                        ==
;                                                                                       pure_result ==>
;                                                                                       (forall (return_val:
;                                                                                           Prims.nat)
;                                                                                         .
;                                                                                           return_val ==
;                                                                                           FStar.SizeT.v
;                                                                                             idx' ==>
;                                                                                           FStar.SizeT.v
;                                                                                             idx' ==
;                                                                                           return_val ==>
;                                                                                           (forall (pure_result:
;                                                                                               Prims.nat)
;                                                                                             .
;                                                                                               FStar.SizeT.fits
;                                                                                                 pure_result
;                                                                                                ==>
;                                                                                               FStar.SizeT.v
;                                                                                                 lb ==
;                                                                                               pure_result ==>
;                                                                                               (forall
;                                                                                                   (return_val:
;                                                                                                   Prims.nat)
;                                                                                                 .
;                                                                                                   return_val ==
;                                                                                                   FStar.SizeT.v
;                                                                                                     lb
;                                                                                                    ==>
;                                                                                                   FStar.SizeT.v
;                                                                                                     lb
;                                                                                                    ==
;                                                                                                   return_val ==>
;                                                                                                   (forall
;                                                                                                       (pure_result:
;                                                                                                       Prims.nat)
;                                                                                                     .
;                                                                                                       FStar.SizeT.fits
;                                                                                                         pure_result
;                                                                                                        ==>
;                                                                                                       FStar.SizeT.v
;                                                                                                         rb
;                                                                                                        ==
;                                                                                                       pure_result ==>
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (return_val:
;                                                                                                           Prims.nat)
;                                                                                                         .
;                                                                                                           return_val ==
;                                                                                                           FStar.SizeT.v
;                                                                                                             rb
;                                                                                                            ==>
;                                                                                                           FStar.SizeT.v
;                                                                                                             rb
;                                                                                                            ==
;                                                                                                           return_val ==>
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (pure_result:
;                                                                                                               Prims.nat)
;                                                                                                             .
;                                                                                                               FStar.SizeT.fits
;                                                                                                                 pure_result
;                                                                                                                ==>
;                                                                                                               FStar.SizeT.v
;                                                                                                                 lb
;                                                                                                                ==
;                                                                                                               pure_result ==>
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (return_val:
;                                                                                                                   Prims.nat)
;                                                                                                                 .
;                                                                                                                   return_val ==
;                                                                                                                   FStar.SizeT.v
;                                                                                                                     lb
;                                                                                                                    ==>
;                                                                                                                   FStar.SizeT.v
;                                                                                                                     lb
;                                                                                                                    ==
;                                                                                                                   return_val ==>
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (any_result:
;                                                                                                                       Prims.int)
;                                                                                                                     .
;                                                                                                                       FStar.SizeT.v
;                                                                                                                         rb
;                                                                                                                        -
;                                                                                                                       FStar.SizeT.v
;                                                                                                                         lb
;                                                                                                                        ==
;                                                                                                                       any_result ==>
;                                                                                                                       FStar.SizeT.v
;                                                                                                                         rb
;                                                                                                                        -
;                                                                                                                       FStar.SizeT.v
;                                                                                                                         lb
;                                                                                                                        >
;                                                                                                                       0 /\
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (return_val:
;                                                                                                                           Prims.pos)
;                                                                                                                         .
;                                                                                                                           return_val ==
;                                                                                                                           FStar.SizeT.v
;                                                                                                                             rb
;                                                                                                                            -
;                                                                                                                           FStar.SizeT.v
;                                                                                                                             lb
;                                                                                                                            ==>
;                                                                                                                           FStar.SizeT.v
;                                                                                                                             rb
;                                                                                                                            -
;                                                                                                                           FStar.SizeT.v
;                                                                                                                             lb
;                                                                                                                            ==
;                                                                                                                           return_val ==>
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (pure_result:
;                                                                                                                               Prims.nat)
;                                                                                                                             .
;                                                                                                                               FStar.SizeT.fits
;                                                                                                                                 pure_result
;                                                                                                                                ==>
;                                                                                                                               FStar.SizeT.v
;                                                                                                                                 mb
;                                                                                                                                ==
;                                                                                                                               pure_result ==>
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (return_val:
;                                                                                                                                   Prims.nat)
;                                                                                                                                 .
;                                                                                                                                   return_val ==
;                                                                                                                                   FStar.SizeT.v
;                                                                                                                                     mb
;                                                                                                                                    ==>
;                                                                                                                                   FStar.SizeT.v
;                                                                                                                                     mb
;                                                                                                                                    ==
;                                                                                                                                   return_val ==>
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (pure_result:
;                                                                                                                                       Prims.nat)
;                                                                                                                                     .
;                                                                                                                                       FStar.SizeT.fits
;                                                                                                                                         pure_result
;                                                                                                                                        ==>
;                                                                                                                                       FStar.SizeT.v
;                                                                                                                                         lb
;                                                                                                                                        ==
;                                                                                                                                       pure_result ==>
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (return_val:
;                                                                                                                                           Prims.nat)
;                                                                                                                                         .
;                                                                                                                                           return_val ==
;                                                                                                                                           FStar.SizeT.v
;                                                                                                                                             lb
;                                                                                                                                            ==>
;                                                                                                                                           FStar.SizeT.v
;                                                                                                                                             lb
;                                                                                                                                            ==
;                                                                                                                                           return_val ==>
;                                                                                                                                           (
;                                                                                                                                             forall
;                                                                                                                                               (any_result:
;                                                                                                                                               Prims.int)
;                                                                                                                                             .
;                                                                                                                                               FStar.SizeT.v
;                                                                                                                                                 mb
;                                                                                                                                                -
;                                                                                                                                               FStar.SizeT.v
;                                                                                                                                                 lb
;                                                                                                                                                ==
;                                                                                                                                               any_result ==>
;                                                                                                                                               FStar.SizeT.v
;                                                                                                                                                 mb
;                                                                                                                                                -
;                                                                                                                                               FStar.SizeT.v
;                                                                                                                                                 lb
;                                                                                                                                                >=
;                                                                                                                                               0 /\
;                                                                                                                                               (
;                                                                                                                                                 forall
;                                                                                                                                                   (return_val:
;                                                                                                                                                   Prims.nat)
;                                                                                                                                                 .
;                                                                                                                                                   return_val ==
;                                                                                                                                                   FStar.SizeT.v
;                                                                                                                                                     mb
;                                                                                                                                                    -
;                                                                                                                                                   FStar.SizeT.v
;                                                                                                                                                     lb
;                                                                                                                                                    ==>
;                                                                                                                                                   FStar.SizeT.v
;                                                                                                                                                     mb
;                                                                                                                                                    -
;                                                                                                                                                   FStar.SizeT.v
;                                                                                                                                                     lb
;                                                                                                                                                    ==
;                                                                                                                                                   return_val ==>
;                                                                                                                                                   (
;                                                                                                                                                     forall
;                                                                                                                                                       (pure_result:
;                                                                                                                                                       Prims.nat)
;                                                                                                                                                     .
;                                                                                                                                                       FStar.SizeT.fits
;                                                                                                                                                         pure_result
;                                                                                                                                                        ==>
;                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                         idx
;                                                                                                                                                        ==
;                                                                                                                                                       pure_result ==>
;                                                                                                                                                       (
;                                                                                                                                                         forall
;                                                                                                                                                           (return_val:
;                                                                                                                                                           Prims.nat)
;                                                                                                                                                         .
;                                                                                                                                                           return_val ==
;                                                                                                                                                           FStar.SizeT.v
;                                                                                                                                                             idx
;                                                                                                                                                            ==>
;                                                                                                                                                           FStar.SizeT.v
;                                                                                                                                                             idx
;                                                                                                                                                            ==
;                                                                                                                                                           return_val ==>
;                                                                                                                                                           (
;                                                                                                                                                             forall
;                                                                                                                                                               (pure_result:
;                                                                                                                                                               Prims.nat)
;                                                                                                                                                             .
;                                                                                                                                                               FStar.SizeT.fits
;                                                                                                                                                                 pure_result
;                                                                                                                                                                ==>
;                                                                                                                                                               FStar.SizeT.v
;                                                                                                                                                                 lb
;                                                                                                                                                                ==
;                                                                                                                                                               pure_result ==>
;                                                                                                                                                               (
;                                                                                                                                                                 forall
;                                                                                                                                                                   (return_val:
;                                                                                                                                                                   Prims.nat)
;                                                                                                                                                                 .
;                                                                                                                                                                   return_val ==
;                                                                                                                                                                   FStar.SizeT.v
;                                                                                                                                                                     lb
;                                                                                                                                                                    ==>
;                                                                                                                                                                   FStar.SizeT.v
;                                                                                                                                                                     lb
;                                                                                                                                                                    ==
;                                                                                                                                                                   return_val ==>
;                                                                                                                                                                   (
;                                                                                                                                                                     forall
;                                                                                                                                                                       (any_result:
;                                                                                                                                                                       Prims.int)
;                                                                                                                                                                     .
;                                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                                         idx
;                                                                                                                                                                        -
;                                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                                         lb
;                                                                                                                                                                        ==
;                                                                                                                                                                       any_result ==>
;                                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                                         idx
;                                                                                                                                                                        -
;                                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                                         lb
;                                                                                                                                                                        >=
;                                                                                                                                                                       0 /\
;                                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                                         idx
;                                                                                                                                                                        -
;                                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                                         lb
;                                                                                                                                                                        <
;                                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                                         rb
;                                                                                                                                                                        -
;                                                                                                                                                                       FStar.SizeT.v
;                                                                                                                                                                         lb
; 
;                                                                                                                                                                   )
;                                                                                                                                                               )
;                                                                                                                                                           )
;                                                                                                                                                       )
;                                                                                                                                                   )
;                                                                                                                                               )
;                                                                                                                                           )
;                                                                                                                                       )
;                                                                                                                                   )
;                                                                                                                               )
;                                                                                                                           )
;                                                                                                                       )
;                                                                                                                   )
;                                                                                                               )
;                                                                                                           )
;                                                                                                       )
;                                                                                                   ))
;                                                                                           ))) /\
;                                                                                   (FStar.SizeT.v idx >=
;                                                                                     FStar.SizeT.v lb
;                                                                                   ) /\
;                                                                                   (forall (pure_result:
;                                                                                       FStar.SizeT.t)
;                                                                                     .
;                                                                                       FStar.SizeT.v pure_result
;                                                                                        ==
;                                                                                       FStar.SizeT.v idx
;                                                                                        -
;                                                                                       FStar.SizeT.v lb
;                                                                                        ==>
;                                                                                       FStar.SizeT.sub
;                                                                                         idx
;                                                                                         lb ==
;                                                                                       pure_result ==>
;                                                                                       (forall (pure_result:
;                                                                                           Prims.bool)
;                                                                                         .
;                                                                                           pure_result ==
;                                                                                           (FStar.SizeT.v
;                                                                                             (FStar.SizeT.sub
;                                                                                                 idx
;                                                                                                 lb) >=
;                                                                                           FStar.SizeT.v
;                                                                                             pure_result
;                                                                                           ) ==>
;                                                                                           FStar.SizeT.gte
;                                                                                             (FStar.SizeT.sub
;                                                                                                 idx
;                                                                                                 lb)
;                                                                                             pure_result
;                                                                                            ==
;                                                                                           pure_result ==>
;                                                                                           (forall (k:
;                                                                                               Prims.pure_post
;                                                                                                 (idx':
;                                                                                                   FStar.SizeT.t
;                                                                                                     {
;                                                                                                       FStar.SizeT.v
;                                                                                                         idx'
;                                                                                                        ==
;                                                                                                       FStar.SizeT.v
;                                                                                                         lb
;                                                                                                        +
;                                                                                                       Pulse.Lib.Swap.Spec.jump
;                                                                                                         (
;                                                                                                           FStar.SizeT.v
;                                                                                                             rb
;                                                                                                            -
;                                                                                                           FStar.SizeT.v
;                                                                                                             lb
; 
;                                                                                                         )
;                                                                                                         (
;                                                                                                           FStar.SizeT.v
;                                                                                                             mb
;                                                                                                            -
;                                                                                                           FStar.SizeT.v
;                                                                                                             lb
; 
;                                                                                                         )
;                                                                                                         (
;                                                                                                           FStar.SizeT.v
;                                                                                                             idx
;                                                                                                            -
;                                                                                                           FStar.SizeT.v
;                                                                                                             lb
; 
;                                                                                                         )
; 
;                                                                                                     }
;                                                                                                 )).
;                                                                                               (forall
;                                                                                                   (x:
;                                                                                                   idx':
;                                                                                                   FStar.SizeT.t
;                                                                                                     {
;                                                                                                       FStar.SizeT.v
;                                                                                                         idx'
;                                                                                                        ==
;                                                                                                       FStar.SizeT.v
;                                                                                                         lb
;                                                                                                        +
;                                                                                                       Pulse.Lib.Swap.Spec.jump
;                                                                                                         (
;                                                                                                           FStar.SizeT.v
;                                                                                                             rb
;                                                                                                            -
;                                                                                                           FStar.SizeT.v
;                                                                                                             lb
; 
;                                                                                                         )
;                                                                                                         (
;                                                                                                           FStar.SizeT.v
;                                                                                                             mb
;                                                                                                            -
;                                                                                                           FStar.SizeT.v
;                                                                                                             lb
; 
;                                                                                                         )
;                                                                                                         (
;                                                                                                           FStar.SizeT.v
;                                                                                                             idx
;                                                                                                            -
;                                                                                                           FStar.SizeT.v
;                                                                                                             lb
; 
;                                                                                                         )
; 
;                                                                                                     })
;                                                                                                 .
;                                                                                                   {:pattern
; 
;                                                                                                     Prims.guard_free
;                                                                                                       (
;                                                                                                         k
;                                                                                                           x
; 
;                                                                                                       )
;                                                                                                     }
;                                                                                                   k x
;                                                                                                   ) ==>
;                                                                                               (FStar.SizeT.gte
;                                                                                                   (FStar.SizeT.sub
;                                                                                                       idx
;                                                                                                       lb
; 
;                                                                                                   )
;                                                                                                   pure_result
;                                                                                                  ==
;                                                                                                 true ==>
;                                                                                                 FStar.SizeT.v
;                                                                                                   idx
;                                                                                                  >=
;                                                                                                 FStar.SizeT.v
;                                                                                                   pure_result
;                                                                                                  /\
;                                                                                                 (forall
;                                                                                                     (pure_result:
;                                                                                                     FStar.SizeT.t)
;                                                                                                   .
;                                                                                                     FStar.SizeT.v
;                                                                                                       pure_result
;                                                                                                      ==
;                                                                                                     FStar.SizeT.v
;                                                                                                       idx
;                                                                                                      -
;                                                                                                     FStar.SizeT.v
;                                                                                                       pure_result
;                                                                                                      ==>
;                                                                                                     FStar.SizeT.sub
;                                                                                                       idx
;                                                                                                       pure_result
;                                                                                                      ==
;                                                                                                     pure_result ==>
;                                                                                                     FStar.SizeT.v
;                                                                                                       (
;                                                                                                         FStar.SizeT.sub
;                                                                                                           idx
;                                                                                                           pure_result
; 
;                                                                                                       )
;                                                                                                      ==
;                                                                                                     FStar.SizeT.v
;                                                                                                       lb
;                                                                                                      +
;                                                                                                     Pulse.Lib.Swap.Spec.jump
;                                                                                                       (
;                                                                                                         FStar.SizeT.v
;                                                                                                           rb
;                                                                                                          -
;                                                                                                         FStar.SizeT.v
;                                                                                                           lb
; 
;                                                                                                       )
;                                                                                                       (
;                                                                                                         FStar.SizeT.v
;                                                                                                           mb
;                                                                                                          -
;                                                                                                         FStar.SizeT.v
;                                                                                                           lb
; 
;                                                                                                       )
;                                                                                                       (
;                                                                                                         FStar.SizeT.v
;                                                                                                           idx
;                                                                                                          -
;                                                                                                         FStar.SizeT.v
;                                                                                                           lb
; 
;                                                                                                       )
; 
;                                                                                                 )) /\
;                                                                                               (~(FStar.SizeT.gte
;                                                                                                     (
;                                                                                                       FStar.SizeT.sub
;                                                                                                         idx
;                                                                                                         lb
; 
;                                                                                                     )
;                                                                                                     pure_result
;                                                                                                    =
;                                                                                                   true
;                                                                                                 ) ==>
;                                                                                                 (forall
;                                                                                                     (b:
;                                                                                                     Prims.bool)
;                                                                                                   .
;                                                                                                     FStar.SizeT.gte
;                                                                                                       (
;                                                                                                         FStar.SizeT.sub
;                                                                                                           idx
;                                                                                                           lb
; 
;                                                                                                       )
;                                                                                                       pure_result
;                                                                                                      ==
;                                                                                                     b ==>
;                                                                                                     FStar.SizeT.v
;                                                                                                       mb
;                                                                                                      >=
;                                                                                                     FStar.SizeT.v
;                                                                                                       lb
;                                                                                                      /\
;                                                                                                     (
;                                                                                                       forall
;                                                                                                         (pure_result:
;                                                                                                         FStar.SizeT.t)
;                                                                                                       .
;                                                                                                         FStar.SizeT.v
;                                                                                                           pure_result
;                                                                                                          ==
;                                                                                                         FStar.SizeT.v
;                                                                                                           mb
;                                                                                                          -
;                                                                                                         FStar.SizeT.v
;                                                                                                           lb
;                                                                                                          ==>
;                                                                                                         FStar.SizeT.sub
;                                                                                                           mb
;                                                                                                           lb
;                                                                                                          ==
;                                                                                                         pure_result ==>
;                                                                                                         FStar.SizeT.fits
;                                                                                                           (
;                                                                                                             FStar.SizeT.v
;                                                                                                               idx
;                                                                                                              +
;                                                                                                             FStar.SizeT.v
;                                                                                                               (
;                                                                                                                 FStar.SizeT.sub
;                                                                                                                   mb
;                                                                                                                   lb
; 
;                                                                                                               )
; 
;                                                                                                           )
;                                                                                                          /\
;                                                                                                         (
;                                                                                                           forall
;                                                                                                             (pure_result:
;                                                                                                             FStar.SizeT.t)
;                                                                                                           .
;                                                                                                             FStar.SizeT.v
;                                                                                                               pure_result
;                                                                                                              ==
;                                                                                                             FStar.SizeT.v
;                                                                                                               idx
;                                                                                                              +
;                                                                                                             FStar.SizeT.v
;                                                                                                               (
;                                                                                                                 FStar.SizeT.sub
;                                                                                                                   mb
;                                                                                                                   lb
; 
;                                                                                                               )
;                                                                                                              ==>
;                                                                                                             FStar.SizeT.add
;                                                                                                               idx
;                                                                                                               (
;                                                                                                                 FStar.SizeT.sub
;                                                                                                                   mb
;                                                                                                                   lb
; 
;                                                                                                               )
;                                                                                                              ==
;                                                                                                             pure_result ==>
;                                                                                                             FStar.SizeT.v
;                                                                                                               (
;                                                                                                                 FStar.SizeT.add
;                                                                                                                   idx
;                                                                                                                   (
;                                                                                                                     FStar.SizeT.sub
;                                                                                                                       mb
;                                                                                                                       lb
; 
;                                                                                                                   )
; 
;                                                                                                               )
;                                                                                                              ==
;                                                                                                             FStar.SizeT.v
;                                                                                                               lb
;                                                                                                              +
;                                                                                                             Pulse.Lib.Swap.Spec.jump
;                                                                                                               (
;                                                                                                                 FStar.SizeT.v
;                                                                                                                   rb
;                                                                                                                  -
;                                                                                                                 FStar.SizeT.v
;                                                                                                                   lb
; 
;                                                                                                               )
;                                                                                                               (
;                                                                                                                 FStar.SizeT.v
;                                                                                                                   mb
;                                                                                                                  -
;                                                                                                                 FStar.SizeT.v
;                                                                                                                   lb
; 
;                                                                                                               )
;                                                                                                               (
;                                                                                                                 FStar.SizeT.v
;                                                                                                                   idx
;                                                                                                                  -
;                                                                                                                 FStar.SizeT.v
;                                                                                                                   lb
; 
;                                                                                                               )
; 
;                                                                                                         )
;                                                                                                     )
;                                                                                                 ))))
;                                                                                   ))))))))))))))))))
;           )))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let impl_jump’
(push) ;; push{0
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
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       (HasType @x1 (FStar.SizeT.t Dummy_value))
       (HasType @x2 (FStar.SizeT.t Dummy_value))
       (HasType @x3 (FStar.SizeT.t Dummy_value))
       (HasType @x4 (Tm_refine_273afe635552b228025514aa1e65d6db @x0 @x2 @x1 @x3)))
      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(54,6-57,19)
      (and
       ;; def=Pulse.Lib.Swap.Common.fst(57,2-62,36); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
       (forall ((@x5 Term) (@x6 Term))
        (! (implies
          (and
           (HasType @x5 (FStar.SizeT.t Dummy_value))
           (HasType @x6 Prims.nat)
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
            (FStar.SizeT.fits @x6))
           ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
           (= (FStar.SizeT.v @x5) @x6))
          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
              (= @x7 (FStar.SizeT.v @x5))
              ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
              (= (FStar.SizeT.v @x5) @x7))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 Prims.nat)
                 ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                 (Valid
                  ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                  (FStar.SizeT.fits @x8))
                 ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                 (= (FStar.SizeT.v @x0) @x8))
                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 Prims.nat)
                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                    (= @x9 (FStar.SizeT.v @x0))
                    ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                    (= (FStar.SizeT.v @x0) @x9))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 Prims.nat)
                       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                       (Valid
                        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                        (FStar.SizeT.fits @x10))
                       ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                       (= (FStar.SizeT.v @x1) @x10))
                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                      (forall ((@x11 Term))
                       (! (implies
                         (and
                          (HasType @x11 Prims.nat)
                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                          (= @x11 (FStar.SizeT.v @x1))
                          ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                          (= (FStar.SizeT.v @x1) @x11))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 Prims.nat)
                             ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                             (Valid
                              ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                              (FStar.SizeT.fits @x12))
                             ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                             (= (FStar.SizeT.v @x0) @x12))
                            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 Prims.nat)
                                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                (= @x13 (FStar.SizeT.v @x0))
                                ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                (= (FStar.SizeT.v @x0) @x13))
                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                               (forall ((@x14 Term))
                                (! (implies
                                  (and
                                   (HasType @x14 Prims.int)
                                   ;; def=Pulse.Lib.Swap.Spec.fst(192,6-192,9); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                   (=
                                    (Prims.op_Subtraction (FStar.SizeT.v @x1) (FStar.SizeT.v @x0))
                                    @x14))
                                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                  (and
                                   ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Common.fst(55,38-55,57)
                                   (or
                                    label_1
                                    ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                    (>
                                     (BoxInt_proj_0
                                      (Prims.op_Subtraction (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))
                                     (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType @x15 Prims.pos)
                                       ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                       (=
                                        @x15
                                        (Prims.op_Subtraction
                                         (FStar.SizeT.v @x1)
                                         (FStar.SizeT.v @x0)))
                                       ;; def=Pulse.Lib.Swap.Spec.fst(192,3-192,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                       (=
                                        (Prims.op_Subtraction
                                         (FStar.SizeT.v @x1)
                                         (FStar.SizeT.v @x0))
                                        @x15))
                                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                      (forall ((@x16 Term))
                                       (! (implies
                                         (and
                                          (HasType @x16 Prims.nat)
                                          ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                          (Valid
                                           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                           (FStar.SizeT.fits @x16))
                                          ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                          (= (FStar.SizeT.v @x2) @x16))
                                         ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                         (forall ((@x17 Term))
                                          (! (implies
                                            (and
                                             (HasType @x17 Prims.nat)
                                             ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                             (= @x17 (FStar.SizeT.v @x2))
                                             ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                             (= (FStar.SizeT.v @x2) @x17))
                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                            (forall ((@x18 Term))
                                             (! (implies
                                               (and
                                                (HasType @x18 Prims.nat)
                                                ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                (Valid
                                                 ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                 (FStar.SizeT.fits @x18))
                                                ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                (= (FStar.SizeT.v @x0) @x18))
                                               ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                               (forall ((@x19 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x19 Prims.nat)
                                                   ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                   (= @x19 (FStar.SizeT.v @x0))
                                                   ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                   (= (FStar.SizeT.v @x0) @x19))
                                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                  (forall ((@x20 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x20 Prims.int)
                                                      ;; def=Pulse.Lib.Swap.Spec.fst(193,6-193,9); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                      (=
                                                       (Prims.op_Subtraction
                                                        (FStar.SizeT.v @x2)
                                                        (FStar.SizeT.v @x0))
                                                       @x20))
                                                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                     (and
                                                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(55,58-55,77)
                                                      (or
                                                       label_2
                                                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                       (>=
                                                        (BoxInt_proj_0
                                                         (Prims.op_Subtraction
                                                          (FStar.SizeT.v @x2)
                                                          (FStar.SizeT.v @x0)))
                                                        (BoxInt_proj_0 (BoxInt 0))))
                                                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                      (forall ((@x21 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x21 Prims.nat)
                                                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                          (=
                                                           @x21
                                                           (Prims.op_Subtraction
                                                            (FStar.SizeT.v @x2)
                                                            (FStar.SizeT.v @x0)))
                                                          ;; def=Pulse.Lib.Swap.Spec.fst(193,3-193,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                          (=
                                                           (Prims.op_Subtraction
                                                            (FStar.SizeT.v @x2)
                                                            (FStar.SizeT.v @x0))
                                                           @x21))
                                                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                         (forall ((@x22 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x22 Prims.nat)
                                                             ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                             (Valid
                                                              ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                              (FStar.SizeT.fits @x22))
                                                             ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                             (= (FStar.SizeT.v @x3) @x22))
                                                            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                            (forall ((@x23 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x23 Prims.nat)
                                                                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                (= @x23 (FStar.SizeT.v @x3))
                                                                ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                (= (FStar.SizeT.v @x3) @x23))
                                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                               (forall ((@x24 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x24 Prims.nat)
                                                                   ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                   (Valid
                                                                    ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                    (FStar.SizeT.fits @x24))
                                                                   ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                   (= (FStar.SizeT.v @x0) @x24))
                                                                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                  (forall ((@x25 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType @x25 Prims.nat)
                                                                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                      (= @x25 (FStar.SizeT.v @x0))
                                                                      ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                      (= (FStar.SizeT.v @x0) @x25))
                                                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                     (forall ((@x26 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType @x26 Prims.int)
                                                                         ;; def=Pulse.Lib.Swap.Spec.fst(194,6-194,17); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                         (=
                                                                          (Prims.op_Subtraction
                                                                           (FStar.SizeT.v @x3)
                                                                           (FStar.SizeT.v @x0))
                                                                          @x26))
                                                                        ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                        (and
                                                                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(55,78-55,98)
                                                                         (or
                                                                          label_3
                                                                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                          (>=
                                                                           (BoxInt_proj_0
                                                                            (Prims.op_Subtraction
                                                                             (FStar.SizeT.v @x3)
                                                                             (FStar.SizeT.v @x0)))
                                                                           (BoxInt_proj_0 (BoxInt 0))))
                                                                         ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Common.fst(55,78-55,98)
                                                                         (or
                                                                          label_4
                                                                          ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                          (<
                                                                           (BoxInt_proj_0
                                                                            (Prims.op_Subtraction
                                                                             (FStar.SizeT.v @x3)
                                                                             (FStar.SizeT.v @x0)))
                                                                           (BoxInt_proj_0
                                                                            (Prims.op_Subtraction
                                                                             (FStar.SizeT.v @x1)
                                                                             (FStar.SizeT.v @x0)))))))
                                                                       :qid @query.21)))
                                                                    :qid @query.20)))
                                                                 :qid @query.19)))
                                                              :qid @query.18)))
                                                           :qid @query.17)))
                                                        :qid @query.16))))
                                                    :qid @query.15)))
                                                 :qid @query.14)))
                                              :qid @query.13)))
                                           :qid @query.12)))
                                        :qid @query.11)))
                                     :qid @query.10))))
                                 :qid @query.9)))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,18-57,19)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.nat)
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,18-57,19)
           (Valid
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,18-57,19)
            (FStar.SizeT.fits @x5))
           ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,15-57,22)
           (= (FStar.SizeT.v @x1) @x5))
          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
              (= @x6 (FStar.SizeT.v @x1))
              ;; def=Pulse.Lib.Swap.Common.fst(57,2-62,36); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
              (= (FStar.SizeT.v @x1) @x6))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,28-57,29)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 Prims.nat)
                 ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,28-57,29)
                 (Valid
                  ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,28-57,29)
                  (FStar.SizeT.fits @x7))
                 ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,25-57,32)
                 (= (FStar.SizeT.v @x0) @x7))
                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 Prims.nat)
                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                    (= @x8 (FStar.SizeT.v @x0))
                    ;; def=Pulse.Lib.Swap.Common.fst(57,2-62,36); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                    (= (FStar.SizeT.v @x0) @x8))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Prims.int)
                       ;; def=Pulse.Lib.Swap.Spec.fst(533,6-533,9); use=Pulse.Lib.Swap.Common.fst(57,6-57,33)
                       (= (Prims.op_Subtraction (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)) @x9))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                      (and
                       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Common.fst(57,14-57,33)
                       (or
                        label_5
                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Common.fst(57,14-57,33)
                        (>
                         (BoxInt_proj_0
                          (Prims.op_Subtraction (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType @x10 Prims.pos)
                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                           (= @x10 (Prims.op_Subtraction (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)))
                           ;; def=Pulse.Lib.Swap.Spec.fst(533,3-533,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                           (= (Prims.op_Subtraction (FStar.SizeT.v @x1) (FStar.SizeT.v @x0)) @x10))
                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,38-57,39)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 Prims.nat)
                              ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,38-57,39)
                              (Valid
                               ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,38-57,39)
                               (FStar.SizeT.fits @x11))
                              ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,35-57,42)
                              (= (FStar.SizeT.v @x2) @x11))
                             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType @x12 Prims.nat)
                                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                 (= @x12 (FStar.SizeT.v @x2))
                                 ;; def=Pulse.Lib.Swap.Common.fst(57,2-62,36); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                 (= (FStar.SizeT.v @x2) @x12))
                                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,48-57,49)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (and
                                    (HasType @x13 Prims.nat)
                                    ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,48-57,49)
                                    (Valid
                                     ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,48-57,49)
                                     (FStar.SizeT.fits @x13))
                                    ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,45-57,52)
                                    (= (FStar.SizeT.v @x0) @x13))
                                   ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (and
                                       (HasType @x14 Prims.nat)
                                       ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                       (= @x14 (FStar.SizeT.v @x0))
                                       ;; def=Pulse.Lib.Swap.Common.fst(57,2-62,36); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                       (= (FStar.SizeT.v @x0) @x14))
                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                      (forall ((@x15 Term))
                                       (! (implies
                                         (and
                                          (HasType @x15 Prims.int)
                                          ;; def=Pulse.Lib.Swap.Spec.fst(534,6-534,9); use=Pulse.Lib.Swap.Common.fst(57,6-57,53)
                                          (=
                                           (Prims.op_Subtraction
                                            (FStar.SizeT.v @x2)
                                            (FStar.SizeT.v @x0))
                                           @x15))
                                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                         (and
                                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(57,34-57,53)
                                          (or
                                           label_6
                                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(57,34-57,53)
                                           (>=
                                            (BoxInt_proj_0
                                             (Prims.op_Subtraction
                                              (FStar.SizeT.v @x2)
                                              (FStar.SizeT.v @x0)))
                                            (BoxInt_proj_0 (BoxInt 0))))
                                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                          (forall ((@x16 Term))
                                           (! (implies
                                             (and
                                              (HasType @x16 Prims.nat)
                                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                              (=
                                               @x16
                                               (Prims.op_Subtraction
                                                (FStar.SizeT.v @x2)
                                                (FStar.SizeT.v @x0)))
                                              ;; def=Pulse.Lib.Swap.Spec.fst(534,3-534,4); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                              (=
                                               (Prims.op_Subtraction
                                                (FStar.SizeT.v @x2)
                                                (FStar.SizeT.v @x0))
                                               @x16))
                                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                             (and
                                              ;; def=Pulse.Lib.Swap.Spec.fst(535,14-535,21); use=Pulse.Lib.Swap.Common.fst(57,54-57,56)
                                              (or
                                               label_7
                                               ;; def=Pulse.Lib.Swap.Spec.fst(535,14-535,21); use=Pulse.Lib.Swap.Common.fst(57,54-57,56)
                                               (<
                                                (BoxInt_proj_0
                                                 (Prims.op_Subtraction
                                                  (FStar.SizeT.v @x2)
                                                  (FStar.SizeT.v @x0)))
                                                (BoxInt_proj_0
                                                 (Prims.op_Subtraction
                                                  (FStar.SizeT.v @x1)
                                                  (FStar.SizeT.v @x0)))))
                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                              (forall ((@x17 Term))
                                               (! (implies
                                                 (HasType @x17 Prims.unit)
                                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,61-57,62)
                                                 (forall ((@x18 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x18 Prims.nat)
                                                     ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,61-57,62)
                                                     (Valid
                                                      ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,61-57,62)
                                                      (FStar.SizeT.fits @x18))
                                                     ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,58-57,66)
                                                     (= (FStar.SizeT.v @x3) @x18))
                                                    ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                    (forall ((@x19 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x19 Prims.nat)
                                                        ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                        (= @x19 (FStar.SizeT.v @x3))
                                                        ;; def=Pulse.Lib.Swap.Common.fst(57,2-62,36); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                        (= (FStar.SizeT.v @x3) @x19))
                                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,72-57,73)
                                                       (forall ((@x20 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x20 Prims.nat)
                                                           ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,72-57,73)
                                                           (Valid
                                                            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(57,72-57,73)
                                                            (FStar.SizeT.fits @x20))
                                                           ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(57,69-57,76)
                                                           (= (FStar.SizeT.v @x0) @x20))
                                                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                          (forall ((@x21 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x21 Prims.nat)
                                                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                              (= @x21 (FStar.SizeT.v @x0))
                                                              ;; def=Pulse.Lib.Swap.Common.fst(57,2-62,36); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                              (= (FStar.SizeT.v @x0) @x21))
                                                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                             (forall ((@x22 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x22 Prims.int)
                                                                 ;; def=Pulse.Lib.Swap.Spec.fst(536,8-536,19); use=Pulse.Lib.Swap.Common.fst(57,6-57,77)
                                                                 (=
                                                                  (Prims.op_Subtraction
                                                                   (FStar.SizeT.v @x3)
                                                                   (FStar.SizeT.v @x0))
                                                                  @x22))
                                                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                (and
                                                                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(57,57-57,77)
                                                                 (or
                                                                  label_8
                                                                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(57,57-57,77)
                                                                  (>=
                                                                   (BoxInt_proj_0
                                                                    (Prims.op_Subtraction
                                                                     (FStar.SizeT.v @x3)
                                                                     (FStar.SizeT.v @x0)))
                                                                   (BoxInt_proj_0 (BoxInt 0))))
                                                                 ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Common.fst(57,57-57,77)
                                                                 (or
                                                                  label_9
                                                                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Common.fst(57,57-57,77)
                                                                  (<
                                                                   (BoxInt_proj_0
                                                                    (Prims.op_Subtraction
                                                                     (FStar.SizeT.v @x3)
                                                                     (FStar.SizeT.v @x0)))
                                                                   (BoxInt_proj_0
                                                                    (Prims.op_Subtraction
                                                                     (FStar.SizeT.v @x1)
                                                                     (FStar.SizeT.v @x0)))))
                                                                 ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                 (forall ((@x23 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType
                                                                      @x23
                                                                      (Pulse.Lib.Swap.Spec.nat_up_to
                                                                       (Prims.op_Subtraction
                                                                        (FStar.SizeT.v @x1)
                                                                        (FStar.SizeT.v @x0))))
                                                                     ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                     (=
                                                                      @x23
                                                                      (Prims.op_Subtraction
                                                                       (FStar.SizeT.v @x3)
                                                                       (FStar.SizeT.v @x0)))
                                                                     ;; def=Pulse.Lib.Swap.Spec.fst(536,3-536,6); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                     (=
                                                                      (Prims.op_Subtraction
                                                                       (FStar.SizeT.v @x3)
                                                                       (FStar.SizeT.v @x0))
                                                                      @x23))
                                                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(57,6-57,13)
                                                                    (forall ((@x24 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType @x24 Prims.unit)
                                                                        ;; def=Pulse.Lib.Swap.Spec.fst(538,2-538,69); use=Pulse.Lib.Swap.Common.fst(57,6-57,13)
                                                                        (=
                                                                         (Pulse.Lib.Swap.Spec.jump
                                                                          (Prims.op_Subtraction
                                                                           (FStar.SizeT.v @x1)
                                                                           (FStar.SizeT.v @x0))
                                                                          (Prims.op_Subtraction
                                                                           (FStar.SizeT.v @x2)
                                                                           (FStar.SizeT.v @x0))
                                                                          (Prims.op_Subtraction
                                                                           (FStar.SizeT.v @x3)
                                                                           (FStar.SizeT.v @x0)))
                                                                         (let
                                                                           ((@lb25
                                                                             (Prims.op_GreaterThanOrEqual
                                                                              (Prims.op_Addition
                                                                               (Prims.op_Subtraction
                                                                                (FStar.SizeT.v @x3)
                                                                                (FStar.SizeT.v @x0))
                                                                               (Prims.op_Subtraction
                                                                                (FStar.SizeT.v @x2)
                                                                                (FStar.SizeT.v @x0)))
                                                                              (Prims.op_Subtraction
                                                                               (FStar.SizeT.v @x1)
                                                                               (FStar.SizeT.v @x0)))))
                                                                          (ite
                                                                           (= @lb25 (BoxBool true))
                                                                           (Prims.op_Subtraction
                                                                            (Prims.op_Subtraction
                                                                             (FStar.SizeT.v @x3)
                                                                             (FStar.SizeT.v @x0))
                                                                            (Prims.op_Subtraction
                                                                             (Prims.op_Subtraction
                                                                              (FStar.SizeT.v @x1)
                                                                              (FStar.SizeT.v @x0))
                                                                             (Prims.op_Subtraction
                                                                              (FStar.SizeT.v @x2)
                                                                              (FStar.SizeT.v @x0))))
                                                                           (Prims.op_Addition
                                                                            (Prims.op_Subtraction
                                                                             (FStar.SizeT.v @x3)
                                                                             (FStar.SizeT.v @x0))
                                                                            (Prims.op_Subtraction
                                                                             (FStar.SizeT.v @x2)
                                                                             (FStar.SizeT.v @x0)))))))
                                                                       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Common.fst(59,18-59,21)
                                                                       (and
                                                                        ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.Swap.Common.fst(59,18-59,21)
                                                                        (or
                                                                         label_10
                                                                         ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.Swap.Common.fst(59,18-59,21)
                                                                         (>=
                                                                          (BoxInt_proj_0
                                                                           (FStar.SizeT.v @x1))
                                                                          (BoxInt_proj_0
                                                                           (FStar.SizeT.v @x2))))
                                                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(59,18-59,21)
                                                                        (forall ((@x25 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x25
                                                                             (FStar.SizeT.t
                                                                              Dummy_value))
                                                                            ;; def=FStar.SizeT.fsti(121,21-121,37); use=Pulse.Lib.Swap.Common.fst(59,18-59,21)
                                                                            (=
                                                                             (FStar.SizeT.v @x25)
                                                                             (Prims.op_Subtraction
                                                                              (FStar.SizeT.v @x1)
                                                                              (FStar.SizeT.v @x2)))
                                                                            ;; def=Pulse.Lib.Swap.Common.fst(59,6-59,25); use=Pulse.Lib.Swap.Common.fst(59,6-59,25)
                                                                            (=
                                                                             (FStar.SizeT.sub
                                                                              @x1
                                                                              @x2)
                                                                             @x25))
                                                                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                           (and
                                                                            ;; def=Pulse.Lib.Swap.Common.fst(60,2-62,36); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                            (forall
                                                                              ((@x26 Term)
                                                                               (@x27 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x26
                                                                                 (FStar.SizeT.t
                                                                                  Dummy_value))
                                                                                (HasType
                                                                                 @x27
                                                                                 Prims.nat)
                                                                                ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                (Valid
                                                                                 ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                 (FStar.SizeT.fits
                                                                                  @x27))
                                                                                ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                (=
                                                                                 (FStar.SizeT.v @x26)
                                                                                 @x27))
                                                                               ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                               (forall ((@x28 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x28
                                                                                    Prims.nat)
                                                                                   ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                   (=
                                                                                    @x28
                                                                                    (FStar.SizeT.v
                                                                                     @x26))
                                                                                   ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                   (=
                                                                                    (FStar.SizeT.v
                                                                                     @x26)
                                                                                    @x28))
                                                                                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                  (forall
                                                                                    ((@x29 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x29
                                                                                       Prims.nat)
                                                                                      ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                      (Valid
                                                                                       ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                       (FStar.SizeT.fits
                                                                                        @x29))
                                                                                      ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                      (=
                                                                                       (FStar.SizeT.v
                                                                                        @x0)
                                                                                       @x29))
                                                                                     ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                     (forall
                                                                                       ((@x30 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x30
                                                                                          Prims.nat)
                                                                                         ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                         (=
                                                                                          @x30
                                                                                          (FStar.SizeT.v
                                                                                           @x0))
                                                                                         ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                         (=
                                                                                          (FStar.SizeT.v
                                                                                           @x0)
                                                                                          @x30))
                                                                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                        (forall
                                                                                          ((@x31
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x31
                                                                                             Prims.nat)
                                                                                            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                            (Valid
                                                                                             ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                             (FStar.SizeT.fits
                                                                                              @x31))
                                                                                            ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                            (=
                                                                                             (FStar.SizeT.v
                                                                                              @x1)
                                                                                             @x31))
                                                                                           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                           (forall
                                                                                             ((@x32
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x32
                                                                                                Prims.nat)
                                                                                               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                               (=
                                                                                                @x32
                                                                                                (FStar.SizeT.v
                                                                                                 @x1))
                                                                                               ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                               (=
                                                                                                (FStar.SizeT.v
                                                                                                 @x1)
                                                                                                @x32))
                                                                                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                              (forall
                                                                                                ((@x33
                                                                                                  Term))
                                                                                               (! (implies
                                                                                                 (and
                                                                                                  (HasType
                                                                                                   @x33
                                                                                                   Prims.nat)
                                                                                                  ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                  (Valid
                                                                                                   ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                   (FStar.SizeT.fits
                                                                                                    @x33))
                                                                                                  ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                  (=
                                                                                                   (FStar.SizeT.v
                                                                                                    @x0)
                                                                                                   @x33))
                                                                                                 ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                 (forall
                                                                                                   ((@x34
                                                                                                     Term))
                                                                                                  (! (implies
                                                                                                    (and
                                                                                                     (HasType
                                                                                                      @x34
                                                                                                      Prims.nat)
                                                                                                     ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                     (=
                                                                                                      @x34
                                                                                                      (FStar.SizeT.v
                                                                                                       @x0))
                                                                                                     ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                     (=
                                                                                                      (FStar.SizeT.v
                                                                                                       @x0)
                                                                                                      @x34))
                                                                                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                    (forall
                                                                                                      ((@x35
                                                                                                        Term))
                                                                                                     (! (implies
                                                                                                       (and
                                                                                                        (HasType
                                                                                                         @x35
                                                                                                         Prims.int)
                                                                                                        ;; def=Pulse.Lib.Swap.Spec.fst(192,6-192,9); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                        (=
                                                                                                         (Prims.op_Subtraction
                                                                                                          (FStar.SizeT.v
                                                                                                           @x1)
                                                                                                          (FStar.SizeT.v
                                                                                                           @x0))
                                                                                                         @x35))
                                                                                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                       (and
                                                                                                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Common.fst(55,38-55,57)
                                                                                                        (or
                                                                                                         label_11
                                                                                                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                         (>
                                                                                                          (BoxInt_proj_0
                                                                                                           (Prims.op_Subtraction
                                                                                                            (FStar.SizeT.v
                                                                                                             @x1)
                                                                                                            (FStar.SizeT.v
                                                                                                             @x0)))
                                                                                                          (BoxInt_proj_0
                                                                                                           (BoxInt
                                                                                                            0))))
                                                                                                        ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                        (forall
                                                                                                          ((@x36
                                                                                                            Term))
                                                                                                         (! (implies
                                                                                                           (and
                                                                                                            (HasType
                                                                                                             @x36
                                                                                                             Prims.pos)
                                                                                                            ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                            (=
                                                                                                             @x36
                                                                                                             (Prims.op_Subtraction
                                                                                                              (FStar.SizeT.v
                                                                                                               @x1)
                                                                                                              (FStar.SizeT.v
                                                                                                               @x0)))
                                                                                                            ;; def=Pulse.Lib.Swap.Spec.fst(192,3-192,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                            (=
                                                                                                             (Prims.op_Subtraction
                                                                                                              (FStar.SizeT.v
                                                                                                               @x1)
                                                                                                              (FStar.SizeT.v
                                                                                                               @x0))
                                                                                                             @x36))
                                                                                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                           (forall
                                                                                                             ((@x37
                                                                                                               Term))
                                                                                                            (! (implies
                                                                                                              (and
                                                                                                               (HasType
                                                                                                                @x37
                                                                                                                Prims.nat)
                                                                                                               ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                               (Valid
                                                                                                                ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                (FStar.SizeT.fits
                                                                                                                 @x37))
                                                                                                               ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                               (=
                                                                                                                (FStar.SizeT.v
                                                                                                                 @x2)
                                                                                                                @x37))
                                                                                                              ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                              (forall
                                                                                                                ((@x38
                                                                                                                  Term))
                                                                                                               (! (implies
                                                                                                                 (and
                                                                                                                  (HasType
                                                                                                                   @x38
                                                                                                                   Prims.nat)
                                                                                                                  ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                  (=
                                                                                                                   @x38
                                                                                                                   (FStar.SizeT.v
                                                                                                                    @x2))
                                                                                                                  ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                  (=
                                                                                                                   (FStar.SizeT.v
                                                                                                                    @x2)
                                                                                                                   @x38))
                                                                                                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                 (forall
                                                                                                                   ((@x39
                                                                                                                     Term))
                                                                                                                  (! (implies
                                                                                                                    (and
                                                                                                                     (HasType
                                                                                                                      @x39
                                                                                                                      Prims.nat)
                                                                                                                     ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                     (Valid
                                                                                                                      ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                      (FStar.SizeT.fits
                                                                                                                       @x39))
                                                                                                                     ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                     (=
                                                                                                                      (FStar.SizeT.v
                                                                                                                       @x0)
                                                                                                                      @x39))
                                                                                                                    ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                    (forall
                                                                                                                      ((@x40
                                                                                                                        Term))
                                                                                                                     (! (implies
                                                                                                                       (and
                                                                                                                        (HasType
                                                                                                                         @x40
                                                                                                                         Prims.nat)
                                                                                                                        ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                        (=
                                                                                                                         @x40
                                                                                                                         (FStar.SizeT.v
                                                                                                                          @x0))
                                                                                                                        ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                        (=
                                                                                                                         (FStar.SizeT.v
                                                                                                                          @x0)
                                                                                                                         @x40))
                                                                                                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                       (forall
                                                                                                                         ((@x41
                                                                                                                           Term))
                                                                                                                        (! (implies
                                                                                                                          (and
                                                                                                                           (HasType
                                                                                                                            @x41
                                                                                                                            Prims.int)
                                                                                                                           ;; def=Pulse.Lib.Swap.Spec.fst(193,6-193,9); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                           (=
                                                                                                                            (Prims.op_Subtraction
                                                                                                                             (FStar.SizeT.v
                                                                                                                              @x2)
                                                                                                                             (FStar.SizeT.v
                                                                                                                              @x0))
                                                                                                                            @x41))
                                                                                                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                          (and
                                                                                                                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(55,58-55,77)
                                                                                                                           (or
                                                                                                                            label_12
                                                                                                                            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                            (>=
                                                                                                                             (BoxInt_proj_0
                                                                                                                              (Prims.op_Subtraction
                                                                                                                               (FStar.SizeT.v
                                                                                                                                @x2)
                                                                                                                               (FStar.SizeT.v
                                                                                                                                @x0)))
                                                                                                                             (BoxInt_proj_0
                                                                                                                              (BoxInt
                                                                                                                               0))))
                                                                                                                           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                           (forall
                                                                                                                             ((@x42
                                                                                                                               Term))
                                                                                                                            (! (implies
                                                                                                                              (and
                                                                                                                               (HasType
                                                                                                                                @x42
                                                                                                                                Prims.nat)
                                                                                                                               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                               (=
                                                                                                                                @x42
                                                                                                                                (Prims.op_Subtraction
                                                                                                                                 (FStar.SizeT.v
                                                                                                                                  @x2)
                                                                                                                                 (FStar.SizeT.v
                                                                                                                                  @x0)))
                                                                                                                               ;; def=Pulse.Lib.Swap.Spec.fst(193,3-193,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                               (=
                                                                                                                                (Prims.op_Subtraction
                                                                                                                                 (FStar.SizeT.v
                                                                                                                                  @x2)
                                                                                                                                 (FStar.SizeT.v
                                                                                                                                  @x0))
                                                                                                                                @x42))
                                                                                                                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                              (forall
                                                                                                                                ((@x43
                                                                                                                                  Term))
                                                                                                                               (! (implies
                                                                                                                                 (and
                                                                                                                                  (HasType
                                                                                                                                   @x43
                                                                                                                                   Prims.nat)
                                                                                                                                  ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                  (Valid
                                                                                                                                   ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                   (FStar.SizeT.fits
                                                                                                                                    @x43))
                                                                                                                                  ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                  (=
                                                                                                                                   (FStar.SizeT.v
                                                                                                                                    @x3)
                                                                                                                                   @x43))
                                                                                                                                 ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                 (forall
                                                                                                                                   ((@x44
                                                                                                                                     Term))
                                                                                                                                  (! (implies
                                                                                                                                    (and
                                                                                                                                     (HasType
                                                                                                                                      @x44
                                                                                                                                      Prims.nat)
                                                                                                                                     ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                     (=
                                                                                                                                      @x44
                                                                                                                                      (FStar.SizeT.v
                                                                                                                                       @x3))
                                                                                                                                     ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                     (=
                                                                                                                                      (FStar.SizeT.v
                                                                                                                                       @x3)
                                                                                                                                      @x44))
                                                                                                                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                    (forall
                                                                                                                                      ((@x45
                                                                                                                                        Term))
                                                                                                                                     (! (implies
                                                                                                                                       (and
                                                                                                                                        (HasType
                                                                                                                                         @x45
                                                                                                                                         Prims.nat)
                                                                                                                                        ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                        (Valid
                                                                                                                                         ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                         (FStar.SizeT.fits
                                                                                                                                          @x45))
                                                                                                                                        ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                        (=
                                                                                                                                         (FStar.SizeT.v
                                                                                                                                          @x0)
                                                                                                                                         @x45))
                                                                                                                                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                       (forall
                                                                                                                                         ((@x46
                                                                                                                                           Term))
                                                                                                                                        (! (implies
                                                                                                                                          (and
                                                                                                                                           (HasType
                                                                                                                                            @x46
                                                                                                                                            Prims.nat)
                                                                                                                                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                           (=
                                                                                                                                            @x46
                                                                                                                                            (FStar.SizeT.v
                                                                                                                                             @x0))
                                                                                                                                           ;; def=Pulse.Lib.Swap.Common.fst(54,6-56,4); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                           (=
                                                                                                                                            (FStar.SizeT.v
                                                                                                                                             @x0)
                                                                                                                                            @x46))
                                                                                                                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                          (forall
                                                                                                                                            ((@x47
                                                                                                                                              Term))
                                                                                                                                           (! (implies
                                                                                                                                             (and
                                                                                                                                              (HasType
                                                                                                                                               @x47
                                                                                                                                               Prims.int)
                                                                                                                                              ;; def=Pulse.Lib.Swap.Spec.fst(194,6-194,17); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                              (=
                                                                                                                                               (Prims.op_Subtraction
                                                                                                                                                (FStar.SizeT.v
                                                                                                                                                 @x3)
                                                                                                                                                (FStar.SizeT.v
                                                                                                                                                 @x0))
                                                                                                                                               @x47))
                                                                                                                                             ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                             (and
                                                                                                                                              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(55,78-55,98)
                                                                                                                                              (or
                                                                                                                                               label_13
                                                                                                                                               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                               (>=
                                                                                                                                                (BoxInt_proj_0
                                                                                                                                                 (Prims.op_Subtraction
                                                                                                                                                  (FStar.SizeT.v
                                                                                                                                                   @x3)
                                                                                                                                                  (FStar.SizeT.v
                                                                                                                                                   @x0)))
                                                                                                                                                (BoxInt_proj_0
                                                                                                                                                 (BoxInt
                                                                                                                                                  0))))
                                                                                                                                              ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Common.fst(55,78-55,98)
                                                                                                                                              (or
                                                                                                                                               label_14
                                                                                                                                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Common.fst(60,2-62,36)
                                                                                                                                               (<
                                                                                                                                                (BoxInt_proj_0
                                                                                                                                                 (Prims.op_Subtraction
                                                                                                                                                  (FStar.SizeT.v
                                                                                                                                                   @x3)
                                                                                                                                                  (FStar.SizeT.v
                                                                                                                                                   @x0)))
                                                                                                                                                (BoxInt_proj_0
                                                                                                                                                 (Prims.op_Subtraction
                                                                                                                                                  (FStar.SizeT.v
                                                                                                                                                   @x1)
                                                                                                                                                  (FStar.SizeT.v
                                                                                                                                                   @x0)))))))
                                                                                                                                            :qid
                                                                                                                                             @query.63)))
                                                                                                                                         :qid
                                                                                                                                          @query.62)))
                                                                                                                                      :qid
                                                                                                                                       @query.61)))
                                                                                                                                   :qid
                                                                                                                                    @query.60)))
                                                                                                                                :qid
                                                                                                                                 @query.59)))
                                                                                                                             :qid
                                                                                                                              @query.58))))
                                                                                                                         :qid
                                                                                                                          @query.57)))
                                                                                                                      :qid
                                                                                                                       @query.56)))
                                                                                                                   :qid
                                                                                                                    @query.55)))
                                                                                                                :qid
                                                                                                                 @query.54)))
                                                                                                             :qid
                                                                                                              @query.53)))
                                                                                                          :qid
                                                                                                           @query.52))))
                                                                                                      :qid
                                                                                                       @query.51)))
                                                                                                   :qid
                                                                                                    @query.50)))
                                                                                                :qid
                                                                                                 @query.49)))
                                                                                             :qid
                                                                                              @query.48)))
                                                                                          :qid
                                                                                           @query.47)))
                                                                                       :qid
                                                                                        @query.46)))
                                                                                    :qid @query.45)))
                                                                                 :qid @query.44)))
                                                                              :qid @query.43))
                                                                            ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.Swap.Common.fst(60,14-60,17)
                                                                            (or
                                                                             label_15
                                                                             ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.Swap.Common.fst(60,14-60,17)
                                                                             (>=
                                                                              (BoxInt_proj_0
                                                                               (FStar.SizeT.v @x3))
                                                                              (BoxInt_proj_0
                                                                               (FStar.SizeT.v @x0))))
                                                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,14-60,17)
                                                                            (forall ((@x26 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x26
                                                                                 (FStar.SizeT.t
                                                                                  Dummy_value))
                                                                                ;; def=FStar.SizeT.fsti(121,21-121,37); use=Pulse.Lib.Swap.Common.fst(60,14-60,17)
                                                                                (=
                                                                                 (FStar.SizeT.v @x26)
                                                                                 (Prims.op_Subtraction
                                                                                  (FStar.SizeT.v @x3)
                                                                                  (FStar.SizeT.v @x0)))
                                                                                ;; def=FStar.SizeT.fsti(162,9-162,10); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                (=
                                                                                 (FStar.SizeT.sub
                                                                                  @x3
                                                                                  @x0)
                                                                                 @x26))
                                                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(60,27-60,30)
                                                                               (forall ((@x27 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x27
                                                                                    Prims.bool)
                                                                                   ;; def=FStar.SizeT.fsti(164,21-164,38); use=Pulse.Lib.Swap.Common.fst(60,27-60,30)
                                                                                   (=
                                                                                    @x27
                                                                                    (Prims.op_GreaterThanOrEqual
                                                                                     (FStar.SizeT.v
                                                                                      (FStar.SizeT.sub
                                                                                       @x3
                                                                                       @x0))
                                                                                     (FStar.SizeT.v
                                                                                      @x25)))
                                                                                   ;; def=Pulse.Lib.Swap.Common.fst(60,5-60,34); use=Pulse.Lib.Swap.Common.fst(60,5-60,34)
                                                                                   (=
                                                                                    (FStar.SizeT.gte
                                                                                     (FStar.SizeT.sub
                                                                                      @x3
                                                                                      @x0)
                                                                                     @x25)
                                                                                    @x27))
                                                                                  (forall
                                                                                    ((@x28 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x28
                                                                                       (Prims.pure_post
                                                                                        U_zero
                                                                                        (Tm_refine_3b2317595f640e8f569c4d95ffd89347
                                                                                         @x0
                                                                                         @x1
                                                                                         @x2
                                                                                         @x3)))
                                                                                      ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                      (forall
                                                                                        ((@x29 Term))
                                                                                       (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                        (Valid
                                                                                         ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                         (ApplyTT
                                                                                          @x28
                                                                                          @x29))
                                                                                        :pattern
                                                                                         ((ApplyTT
                                                                                           @x28
                                                                                           @x29))
                                                                                        :qid
                                                                                         @query.67)))
                                                                                     ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                     (and
                                                                                      (implies
                                                                                       ;; def=Pulse.Lib.Swap.Common.fst(60,5-60,34); use=Pulse.Lib.Swap.Common.fst(60,5-60,34)
                                                                                       (=
                                                                                        (FStar.SizeT.gte
                                                                                         (FStar.SizeT.sub
                                                                                          @x3
                                                                                          @x0)
                                                                                         @x25)
                                                                                        (BoxBool
                                                                                         true))
                                                                                       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Common.fst(61,15-61,18)
                                                                                       (and
                                                                                        ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.Swap.Common.fst(61,15-61,18)
                                                                                        (or
                                                                                         label_16
                                                                                         ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.Swap.Common.fst(61,15-61,18)
                                                                                         (>=
                                                                                          (BoxInt_proj_0
                                                                                           (FStar.SizeT.v
                                                                                            @x3))
                                                                                          (BoxInt_proj_0
                                                                                           (FStar.SizeT.v
                                                                                            @x25))))
                                                                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(61,15-61,18)
                                                                                        (forall
                                                                                          ((@x29
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x29
                                                                                             (FStar.SizeT.t
                                                                                              Dummy_value))
                                                                                            ;; def=FStar.SizeT.fsti(121,21-121,37); use=Pulse.Lib.Swap.Common.fst(61,15-61,18)
                                                                                            (=
                                                                                             (FStar.SizeT.v
                                                                                              @x29)
                                                                                             (Prims.op_Subtraction
                                                                                              (FStar.SizeT.v
                                                                                               @x3)
                                                                                              (FStar.SizeT.v
                                                                                               @x25)))
                                                                                            ;; def=Pulse.Lib.Swap.Common.fst(54,6-61,22); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                            (=
                                                                                             (FStar.SizeT.sub
                                                                                              @x3
                                                                                              @x25)
                                                                                             @x29))
                                                                                           ;; def=Pulse.Lib.Swap.Common.fst(55,6-55,98); use=Pulse.Lib.Swap.Common.fst(61,7-61,22)
                                                                                           (or
                                                                                            label_17
                                                                                            ;; def=Pulse.Lib.Swap.Common.fst(55,6-55,98); use=Pulse.Lib.Swap.Common.fst(61,7-61,22)
                                                                                            (=
                                                                                             (FStar.SizeT.v
                                                                                              (FStar.SizeT.sub
                                                                                               @x3
                                                                                               @x25))
                                                                                             (Prims.op_Addition
                                                                                              (FStar.SizeT.v
                                                                                               @x0)
                                                                                              (Pulse.Lib.Swap.Spec.jump
                                                                                               (Prims.op_Subtraction
                                                                                                (FStar.SizeT.v
                                                                                                 @x1)
                                                                                                (FStar.SizeT.v
                                                                                                 @x0))
                                                                                               (Prims.op_Subtraction
                                                                                                (FStar.SizeT.v
                                                                                                 @x2)
                                                                                                (FStar.SizeT.v
                                                                                                 @x0))
                                                                                               (Prims.op_Subtraction
                                                                                                (FStar.SizeT.v
                                                                                                 @x3)
                                                                                                (FStar.SizeT.v
                                                                                                 @x0)))))))
                                                                                          :qid
                                                                                           @query.68))))
                                                                                      (implies
                                                                                       ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                       (not
                                                                                        ;; def=Pulse.Lib.Swap.Common.fst(60,5-60,34); use=Pulse.Lib.Swap.Common.fst(60,5-60,34)
                                                                                        (=
                                                                                         (FStar.SizeT.gte
                                                                                          (FStar.SizeT.sub
                                                                                           @x3
                                                                                           @x0)
                                                                                          @x25)
                                                                                         (BoxBool
                                                                                          true)))
                                                                                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                       (forall
                                                                                         ((@x29 Term))
                                                                                        (! (implies
                                                                                          (and
                                                                                           (HasType
                                                                                            @x29
                                                                                            Prims.bool)
                                                                                           ;; def=Pulse.Lib.Swap.Common.fst(60,5-62,36); use=Pulse.Lib.Swap.Common.fst(60,5-62,36)
                                                                                           (=
                                                                                            (FStar.SizeT.gte
                                                                                             (FStar.SizeT.sub
                                                                                              @x3
                                                                                              @x0)
                                                                                             @x25)
                                                                                            @x29))
                                                                                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Common.fst(62,28-62,31)
                                                                                          (and
                                                                                           ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.Swap.Common.fst(62,28-62,31)
                                                                                           (or
                                                                                            label_18
                                                                                            ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.Swap.Common.fst(62,28-62,31)
                                                                                            (>=
                                                                                             (BoxInt_proj_0
                                                                                              (FStar.SizeT.v
                                                                                               @x2))
                                                                                             (BoxInt_proj_0
                                                                                              (FStar.SizeT.v
                                                                                               @x0))))
                                                                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(62,28-62,31)
                                                                                           (forall
                                                                                             ((@x30
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x30
                                                                                                (FStar.SizeT.t
                                                                                                 Dummy_value))
                                                                                               ;; def=FStar.SizeT.fsti(121,21-121,37); use=Pulse.Lib.Swap.Common.fst(62,28-62,31)
                                                                                               (=
                                                                                                (FStar.SizeT.v
                                                                                                 @x30)
                                                                                                (Prims.op_Subtraction
                                                                                                 (FStar.SizeT.v
                                                                                                  @x2)
                                                                                                 (FStar.SizeT.v
                                                                                                  @x0)))
                                                                                               ;; def=FStar.SizeT.fsti(115,11-115,12); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                               (=
                                                                                                (FStar.SizeT.sub
                                                                                                 @x2
                                                                                                 @x0)
                                                                                                @x30))
                                                                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Common.fst(62,15-62,18)
                                                                                              (and
                                                                                               ;; def=FStar.SizeT.fsti(116,12-116,30); use=Pulse.Lib.Swap.Common.fst(62,15-62,18)
                                                                                               (or
                                                                                                label_19
                                                                                                ;; def=FStar.SizeT.fsti(116,12-116,30); use=Pulse.Lib.Swap.Common.fst(62,15-62,18)
                                                                                                (Valid
                                                                                                 ;; def=FStar.SizeT.fsti(116,12-116,30); use=Pulse.Lib.Swap.Common.fst(62,15-62,18)
                                                                                                 (FStar.SizeT.fits
                                                                                                  (Prims.op_Addition
                                                                                                   (FStar.SizeT.v
                                                                                                    @x3)
                                                                                                   (FStar.SizeT.v
                                                                                                    (FStar.SizeT.sub
                                                                                                     @x2
                                                                                                     @x0))))))
                                                                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(62,15-62,18)
                                                                                               (forall
                                                                                                 ((@x31
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (and
                                                                                                   (HasType
                                                                                                    @x31
                                                                                                    (FStar.SizeT.t
                                                                                                     Dummy_value))
                                                                                                   ;; def=FStar.SizeT.fsti(117,21-117,37); use=Pulse.Lib.Swap.Common.fst(62,15-62,18)
                                                                                                   (=
                                                                                                    (FStar.SizeT.v
                                                                                                     @x31)
                                                                                                    (Prims.op_Addition
                                                                                                     (FStar.SizeT.v
                                                                                                      @x3)
                                                                                                     (FStar.SizeT.v
                                                                                                      (FStar.SizeT.sub
                                                                                                       @x2
                                                                                                       @x0))))
                                                                                                   ;; def=Pulse.Lib.Swap.Common.fst(54,6-62,36); use=Pulse.Lib.Swap.Common.fst(57,2-62,36)
                                                                                                   (=
                                                                                                    (FStar.SizeT.add
                                                                                                     @x3
                                                                                                     (FStar.SizeT.sub
                                                                                                      @x2
                                                                                                      @x0))
                                                                                                    @x31))
                                                                                                  ;; def=Pulse.Lib.Swap.Common.fst(55,6-55,98); use=Pulse.Lib.Swap.Common.fst(62,7-62,36)
                                                                                                  (or
                                                                                                   label_20
                                                                                                   ;; def=Pulse.Lib.Swap.Common.fst(55,6-55,98); use=Pulse.Lib.Swap.Common.fst(62,7-62,36)
                                                                                                   (=
                                                                                                    (FStar.SizeT.v
                                                                                                     (FStar.SizeT.add
                                                                                                      @x3
                                                                                                      (FStar.SizeT.sub
                                                                                                       @x2
                                                                                                       @x0)))
                                                                                                    (Prims.op_Addition
                                                                                                     (FStar.SizeT.v
                                                                                                      @x0)
                                                                                                     (Pulse.Lib.Swap.Spec.jump
                                                                                                      (Prims.op_Subtraction
                                                                                                       (FStar.SizeT.v
                                                                                                        @x1)
                                                                                                       (FStar.SizeT.v
                                                                                                        @x0))
                                                                                                      (Prims.op_Subtraction
                                                                                                       (FStar.SizeT.v
                                                                                                        @x2)
                                                                                                       (FStar.SizeT.v
                                                                                                        @x0))
                                                                                                      (Prims.op_Subtraction
                                                                                                       (FStar.SizeT.v
                                                                                                        @x3)
                                                                                                       (FStar.SizeT.v
                                                                                                        @x0)))))))
                                                                                                 :qid
                                                                                                  @query.71))))
                                                                                             :qid
                                                                                              @query.70))))
                                                                                         :qid
                                                                                          @query.69)))))
                                                                                    :qid @query.66)))
                                                                                 :qid @query.65)))
                                                                              :qid @query.64))))
                                                                          :qid @query.42))))
                                                                      :qid @query.41)))
                                                                   :qid @query.40))))
                                                               :qid @query.39)))
                                                            :qid @query.38)))
                                                         :qid @query.37)))
                                                      :qid @query.36)))
                                                   :qid @query.35)))
                                                :qid @query.34))))
                                            :qid @query.33))))
                                        :qid @query.32)))
                                     :qid @query.31)))
                                  :qid @query.30)))
                               :qid @query.29)))
                            :qid @query.28)))
                         :qid @query.27))))
                     :qid @query.26)))
                  :qid @query.25)))
               :qid @query.24)))
            :qid @query.23)))
         :qid @query.22))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_20")
(echo "label_19")
(echo "label_18")
(echo "label_17")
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

; QUERY ID: (Pulse.Lib.Swap.Common.impl_jump, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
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
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___213 () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_eae077b93f29b28da7efa0d96e27d8f9 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=Pulse.Lib.Swap.Common.fst(69,28-69,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_eae077b93f29b28da7efa0d96e27d8f9 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_eae077b93f29b28da7efa0d96e27d8f9 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_eae077b93f29b28da7efa0d96e27d8f9))
  :named refinement_kinding_Tm_refine_eae077b93f29b28da7efa0d96e27d8f9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=Pulse.Lib.Swap.Common.fst(69,28-69,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_eae077b93f29b28da7efa0d96e27d8f9 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_eae077b93f29b28da7efa0d96e27d8f9 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_eae077b93f29b28da7efa0d96e27d8f9))
  :named refinement_interpretation_Tm_refine_eae077b93f29b28da7efa0d96e27d8f9))
; haseq for Tm_refine_eae077b93f29b28da7efa0d96e27d8f9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=Pulse.Lib.Swap.Common.fst(69,28-69,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_eae077b93f29b28da7efa0d96e27d8f9 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_eae077b93f29b28da7efa0d96e27d8f9 @u0 @x1 @x2))))
    :qid haseqTm_refine_eae077b93f29b28da7efa0d96e27d8f9))
  :named haseqTm_refine_eae077b93f29b28da7efa0d96e27d8f9))
; Encoding query formula : forall (t: Type) (s: FStar.Seq.Base.seq t).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       0 <= FStar.Seq.Base.length s && FStar.Seq.Base.length s <= FStar.Seq.Base.length s) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           s == FStar.Seq.Base.slice s 0 (FStar.Seq.Base.length s) ==> p pure_result) ==>
;       0 <= FStar.Seq.Base.length s && FStar.Seq.Base.length s <= FStar.Seq.Base.length s /\
;       (forall (return_val: j: Prims.nat{0 <= j && j <= FStar.Seq.Base.length s}).
;           return_val == FStar.Seq.Base.length s ==>
;           (forall (any_result: FStar.Seq.Base.seq t).
;               FStar.Seq.Base.slice s 0 (FStar.Seq.Base.length s) == any_result ==>
;               (forall (any_result: Prims.prop).
;                   FStar.Seq.Base.equal s (FStar.Seq.Base.slice s 0 (FStar.Seq.Base.length s)) ==
;                   any_result ==>
;                   FStar.Seq.Base.equal s (FStar.Seq.Base.slice s 0 (FStar.Seq.Base.length s)) /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.Seq.Base.equal s (FStar.Seq.Base.slice s 0 (FStar.Seq.Base.length s)) ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let seq_slice_full’
(push) ;; push{0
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
      (and (HasType @x0 (Tm_type uu___213)) (HasType @x1 (FStar.Seq.Base.seq uu___213 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Swap.Common.fst(69,2-69,53); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
          (and
           ;; def=Pulse.Lib.Swap.Common.fst(68,22-68,36); use=Pulse.Lib.Swap.Common.fst(68,22-68,36)
           (or
            label_1
            (BoxBool_proj_0
             (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.Seq.Base.length uu___213 @x0 @x1))))
           ;; def=Pulse.Lib.Swap.Common.fst(68,22-68,36); use=Pulse.Lib.Swap.Common.fst(68,22-68,36)
           (or
            label_2
            (BoxBool_proj_0
             (Prims.op_LessThanOrEqual
              (FStar.Seq.Base.length uu___213 @x0 @x1)
              (FStar.Seq.Base.length uu___213 @x0 @x1))))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=Pulse.Lib.Swap.Common.fst(68,2-68,37); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
               (or
                label_4
                ;; def=Pulse.Lib.Swap.Common.fst(68,2-68,37); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
                (=
                 @x1
                 (FStar.Seq.Base.slice
                  uu___213
                  @x0
                  @x1
                  (BoxInt 0)
                  (FStar.Seq.Base.length uu___213 @x0 @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
                (ApplyTT @x2 @x3)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
          (and
           ;; def=Pulse.Lib.Swap.Common.fst(69,38-69,52); use=Pulse.Lib.Swap.Common.fst(69,38-69,52)
           (or
            label_5
            (BoxBool_proj_0
             (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.Seq.Base.length uu___213 @x0 @x1))))
           ;; def=Pulse.Lib.Swap.Common.fst(69,38-69,52); use=Pulse.Lib.Swap.Common.fst(69,38-69,52)
           (or
            label_6
            (BoxBool_proj_0
             (Prims.op_LessThanOrEqual
              (FStar.Seq.Base.length uu___213 @x0 @x1)
              (FStar.Seq.Base.length uu___213 @x0 @x1))))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (Tm_refine_eae077b93f29b28da7efa0d96e27d8f9 uu___213 @x0 @x1))
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
               (= @x3 (FStar.Seq.Base.length uu___213 @x0 @x1)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (FStar.Seq.Base.seq uu___213 @x0))
                  ;; def=FStar.Seq.Base.fsti(166,32-166,34); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
                  (=
                   (FStar.Seq.Base.slice
                    uu___213
                    @x0
                    @x1
                    (BoxInt 0)
                    (FStar.Seq.Base.length uu___213 @x0 @x1))
                   @x4))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.prop)
                     ;; def=Prims.fst(620,13-620,14); use=Pulse.Lib.Swap.Common.fst(69,2-69,53)
                     (=
                      (FStar.Seq.Base.equal
                       uu___213
                       @x0
                       @x1
                       (FStar.Seq.Base.slice
                        uu___213
                        @x0
                        @x1
                        (BoxInt 0)
                        (FStar.Seq.Base.length uu___213 @x0 @x1)))
                      @x5))
                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                    (and
                     ;; def=Pulse.Lib.Swap.Common.fst(69,9-69,53); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                     (or
                      label_7
                      ;; def=Pulse.Lib.Swap.Common.fst(69,9-69,53); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                      (Valid
                       ;; def=Pulse.Lib.Swap.Common.fst(69,9-69,53); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                       (FStar.Seq.Base.equal
                        uu___213
                        @x0
                        @x1
                        (FStar.Seq.Base.slice
                         uu___213
                         @x0
                         @x1
                         (BoxInt 0)
                         (FStar.Seq.Base.length uu___213 @x0 @x1)))))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=Pulse.Lib.Swap.Common.fst(69,9-69,53); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                         (Valid
                          ;; def=Pulse.Lib.Swap.Common.fst(69,9-69,53); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                          (FStar.Seq.Base.equal
                           uu___213
                           @x0
                           @x1
                           (FStar.Seq.Base.slice
                            uu___213
                            @x0
                            @x1
                            (BoxInt 0)
                            (FStar.Seq.Base.length uu___213 @x0 @x1)))))
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Common.fst(69,2-69,8)
                         (ApplyTT @x2 @x6)))
                       :qid @query.7))))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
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

; QUERY ID: (Pulse.Lib.Swap.Common.seq_slice_full, 1)
; STATUS: unsat
