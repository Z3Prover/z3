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
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Star@tok () Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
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
(declare-fun Pulse.Lib.Swap.Spec.iter_fun (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.jump (Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.jump@tok () Term)
(declare-fun Pulse.Lib.Swap.Spec.jump_coverage_strong (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.nat_up_to (Term) Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: t -> Prims.GTot t
(declare-fun Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 (Term Universe) Term)
; n: pos -> l: nat -> x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2 () Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1 (Term Term Term Term) Term)
(declare-fun Tm_refine_763fc226cd7e5ac41e323fb686f29adf (Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
  (= (Term_constr_id __@x0) 112)
  (=
   __@x0
   (Pulse.Lib.Swap.Spec.Mkbezout_t
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@d __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.int_multiply_cm; Namespace FStar.Algebra.CommMonoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Star@tok))
  :named @kick_partial_app_1dfe2940aab437e3a51b0ac4a69b8081))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Swap.Spec.jump@tok))
  :named @kick_partial_app_ada738780ea127968515eeccddea1553))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.int_plus_cm; Namespace FStar.Algebra.CommMonoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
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
; interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u2))
     ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
     (forall ((@x3 Term))
      (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x1))
       :pattern ((ApplyTT @x0 @x3))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u2)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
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
   (! (= 112 (Term_constr_id (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.Lib.Swap.Spec.Mkbezout_t))
  :named constructor_distinct_Pulse.Lib.Swap.Spec.Mkbezout_t))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (= 106 (Term_constr_id Pulse.Lib.Swap.Spec.bezout_t))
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
; Equation for fuel-instrumented recursive function: Pulse.Lib.Swap.Spec.iter_fun
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x2 @u1))
      (HasType @x4 Prims.nat)
      (HasType @x5 @x2))
     (=
      (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (let ((@lb6 (Prims.op_Equality Prims.int @x4 (BoxInt 0))))
       (ite
        (= @lb6 (BoxBool true))
        @x5
        (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
         @u0
         @u1
         @x2
         @x3
         (Prims.op_Subtraction @x4 (BoxInt 1))
         (ApplyTT @x3 @x5))))))
    :weight 0
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage_strong; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(342,8-342,11); use=Pulse.Lib.Swap.Spec.fst(342,8-342,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_60319750c54c756fe9d0acd2a7c0bcd1))
  :named haseqTm_refine_60319750c54c756fe9d0acd2a7c0bcd1))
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
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
  :named kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
; kinding_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (HasType Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
; Lemma: Pulse.Lib.Swap.Spec.jump_coverage_strong_bound
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage_strong_bound; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
      (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
     ;; def=Pulse.Lib.Swap.Spec.fst(379,2-381,3); use=Pulse.Lib.Swap.Spec.fst(379,2-381,3)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(379,3-379,12); use=Pulse.Lib.Swap.Spec.fst(379,3-379,12)
      (>
       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
       (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Swap.Spec.fst(380,4-380,40); use=Pulse.Lib.Swap.Spec.fst(380,4-380,40)
      (<
       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.jump_coverage_strong @x0 @x1 @x2 @x3))
       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))))
    :pattern ((Pulse.Lib.Swap.Spec.jump_coverage_strong @x0 @x1 @x2 @x3))
    :qid lemma_Pulse.Lib.Swap.Spec.jump_coverage_strong_bound))
  :named lemma_Pulse.Lib.Swap.Spec.jump_coverage_strong_bound))
; Lemma: Pulse.Lib.Swap.Spec.jump_iter_inj
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_iter_inj; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      (HasType @x2 Pulse.Lib.Swap.Spec.bezout_t)
      (HasType @x3 Prims.nat)
      (HasType @x4 Prims.nat)
      (HasType @x5 Prims.nat)
      (HasType @x6 Prims.nat)
      ;; def=Pulse.Lib.Swap.Spec.fst(485,4-485,9); use=Pulse.Lib.Swap.Spec.fst(485,4-485,9)
      (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Swap.Spec.fst(486,4-486,9); use=Pulse.Lib.Swap.Spec.fst(486,4-486,9)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(487,4-487,21)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(487,4-487,21)
       (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
      ;; def=Pulse.Lib.Swap.Spec.fst(488,4-488,12); use=Pulse.Lib.Swap.Spec.fst(488,4-488,12)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(489,4-489,12); use=Pulse.Lib.Swap.Spec.fst(489,4-489,12)
      (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(490,4-490,14); use=Pulse.Lib.Swap.Spec.fst(490,4-490,14)
      (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(491,4-491,14); use=Pulse.Lib.Swap.Spec.fst(491,4-491,14)
      (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(492,4-492,58); use=Pulse.Lib.Swap.Spec.fst(492,4-492,58)
      (=
       (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
        ZFuel
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x0)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
        @x5
        @x3)
       (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
        ZFuel
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x0)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
        @x6
        @x4)))
     ;; def=Pulse.Lib.Swap.Spec.fst(494,11-497,3); use=Pulse.Lib.Swap.Spec.fst(494,11-497,3)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(495,4-495,12); use=Pulse.Lib.Swap.Spec.fst(495,4-495,12)
      (= @x3 @x4)
      ;; def=Pulse.Lib.Swap.Spec.fst(496,4-496,12); use=Pulse.Lib.Swap.Spec.fst(496,4-496,12)
      (= @x5 @x6)))
    :pattern
     ((Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
       ZFuel
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to @x0)
       (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
       @x5
       @x3)
      (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
       ZFuel
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to @x0)
       (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
       @x6
       @x4)
      (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid lemma_Pulse.Lib.Swap.Spec.jump_iter_inj))
  :named lemma_Pulse.Lib.Swap.Spec.jump_iter_inj))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage_strong; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(342,8-342,11); use=Pulse.Lib.Swap.Spec.fst(342,8-342,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Lib.Swap.Spec.fst(345,4-345,40); use=Pulse.Lib.Swap.Spec.fst(345,4-345,40)
      (=
       @x2
       (Pulse.Lib.Swap.Spec.iter_fun
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x3)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
        @x1
        (Prims.op_Modulus @x2 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x5))))
      ;; def=Pulse.Lib.Swap.Spec.fst(346,4-346,79); use=Pulse.Lib.Swap.Spec.fst(346,4-346,79)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 Prims.nat)
          ;; def=Pulse.Lib.Swap.Spec.fst(346,24-346,30); use=Pulse.Lib.Swap.Spec.fst(346,24-346,30)
          (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x1)))
         ;; def=Pulse.Lib.Swap.Spec.fst(346,35-346,78); use=Pulse.Lib.Swap.Spec.fst(346,35-346,78)
         (not
          ;; def=Pulse.Lib.Swap.Spec.fst(346,38-346,77); use=Pulse.Lib.Swap.Spec.fst(346,38-346,77)
          (=
           @x2
           (Pulse.Lib.Swap.Spec.iter_fun
            U_zero
            (Pulse.Lib.Swap.Spec.nat_up_to @x3)
            (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
            @x6
            (Prims.op_Modulus @x2 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x5))))))
        :qid refinement_interpretation_Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1))
  :named refinement_interpretation_Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage_strong; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(342,8-342,11); use=Pulse.Lib.Swap.Spec.fst(342,8-342,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1))
  :named refinement_kinding_Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1))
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
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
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
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Star@tok @x0) @x1) (Prims.op_Star @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Star@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Star))
  :named token_correspondence_Prims.op_Star))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x2 @u1))
      (HasType @x4 Prims.nat)
      (HasType @x5 @x2))
     (HasType (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5) @x2))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u0))
      (HasType @x3 Prims.nat)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Swap.Spec.iter_fun))
  :named typing_Pulse.Lib.Swap.Spec.iter_fun))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage_strong; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(337,4-337,24); use=Pulse.Lib.Swap.Spec.fst(337,4-337,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
      (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
     (HasType
      (Pulse.Lib.Swap.Spec.jump_coverage_strong @x0 @x1 @x2 @x3)
      (Tm_refine_60319750c54c756fe9d0acd2a7c0bcd1 @x3 @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Swap.Spec.jump_coverage_strong @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Swap.Spec.jump_coverage_strong))
  :named typing_Pulse.Lib.Swap.Spec.jump_coverage_strong))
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
(declare-fun label_24 () Bool)
(declare-fun label_23 () Bool)
(declare-fun label_22 () Bool)
(declare-fun label_21 () Bool)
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
; _: nat_up_to n -> prop
(declare-fun Tm_arrow_d004c5260bd589248b833b19369763d2 (Term) Term)
; kinding_Tm_arrow_d004c5260bd589248b833b19369763d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(510,6-510,25); use=Pulse.Lib.Swap.Spec.fst(510,6-510,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named kinding_Tm_arrow_d004c5260bd589248b833b19369763d2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(510,6-510,25); use=Pulse.Lib.Swap.Spec.fst(510,6-510,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_d004c5260bd589248b833b19369763d2))
; interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(510,6-510,25); use=Pulse.Lib.Swap.Spec.fst(510,6-510,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(510,6-510,25); use=Pulse.Lib.Swap.Spec.fst(510,6-510,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2))
; _: nat_up_to b.d -> Prims.GTot prop
(declare-fun Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 (Term) Term)
; kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,15-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
  :named kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,15-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
; interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,15-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(515,15-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x1)))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))

(declare-fun Tm_refine_2143ecdc0b6ea8094ceed004445e75ae (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(514,12-516,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2143ecdc0b6ea8094ceed004445e75ae @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2143ecdc0b6ea8094ceed004445e75ae @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2143ecdc0b6ea8094ceed004445e75ae))
  :named refinement_kinding_Tm_refine_2143ecdc0b6ea8094ceed004445e75ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(514,12-516,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2143ecdc0b6ea8094ceed004445e75ae @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Spec.fst(514,12-516,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType
           @x6
           (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
          (HasType
           @x7
           (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))))
         ;; def=Pulse.Lib.Swap.Spec.fst(515,53-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
         (Valid
          ;; def=Pulse.Lib.Swap.Spec.fst(515,53-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
          (ApplyTT
           @x3
           (Pulse.Lib.Swap.Spec.iter_fun
            U_zero
            (Pulse.Lib.Swap.Spec.nat_up_to @x4)
            (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
            @x7
            @x6))))
        :qid refinement_interpretation_Tm_refine_2143ecdc0b6ea8094ceed004445e75ae.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2143ecdc0b6ea8094ceed004445e75ae @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2143ecdc0b6ea8094ceed004445e75ae))
  :named refinement_interpretation_Tm_refine_2143ecdc0b6ea8094ceed004445e75ae))
; haseq for Tm_refine_2143ecdc0b6ea8094ceed004445e75ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(514,12-516,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2143ecdc0b6ea8094ceed004445e75ae @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2143ecdc0b6ea8094ceed004445e75ae @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2143ecdc0b6ea8094ceed004445e75ae))
  :named haseqTm_refine_2143ecdc0b6ea8094ceed004445e75ae))

; k: nat_up_to b.q_n -> Prims.GTot prop
(declare-fun Tm_arrow_eee5d242a46344558280f128d10abb05 (Term) Term)
; kinding_Tm_arrow_eee5d242a46344558280f128d10abb05
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,34-515,49); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_eee5d242a46344558280f128d10abb05))
  :named kinding_Tm_arrow_eee5d242a46344558280f128d10abb05))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,34-515,49); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_eee5d242a46344558280f128d10abb05))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_eee5d242a46344558280f128d10abb05))
; interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,34-515,49); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(515,34-515,49); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x1)))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05))
(declare-fun Tm_abs_b956c2fede98610bf3505d4aa1c17586 (Term Term Term Term Term) Term)
; typing_Tm_abs_b956c2fede98610bf3505d4aa1c17586
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,30-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_b956c2fede98610bf3505d4aa1c17586 @x0 @x1 @x2 @x3 @x4)
     (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0))
    :pattern ((Tm_abs_b956c2fede98610bf3505d4aa1c17586 @x0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_b956c2fede98610bf3505d4aa1c17586))
  :named typing_Tm_abs_b956c2fede98610bf3505d4aa1c17586))
; interpretation_Tm_abs_b956c2fede98610bf3505d4aa1c17586
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,30-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_b956c2fede98610bf3505d4aa1c17586 @x1 @x2 @x3 @x4 @x5) @x0)
     (ApplyTT
      @x2
      (Pulse.Lib.Swap.Spec.iter_fun
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to @x3)
       (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
       @x0
       @x5)))
    :pattern ((ApplyTT (Tm_abs_b956c2fede98610bf3505d4aa1c17586 @x1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_b956c2fede98610bf3505d4aa1c17586))
  :named interpretation_Tm_abs_b956c2fede98610bf3505d4aa1c17586))

(declare-fun Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 (Term Term Term Term) Term)
; typing_Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,30-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 @x0 @x1 @x2 @x3)
     (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0))
    :pattern ((Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7))
  :named typing_Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7))
; interpretation_Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,30-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 @x1 @x2 @x3 @x4) @x0)
     (Prims.l_Forall
      U_zero
      (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x1))
      (Tm_abs_b956c2fede98610bf3505d4aa1c17586 @x1 @x2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7))
  :named interpretation_Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(514,12-516,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
       (Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 @x0 @x1 @x2 @x3)))
     ;; def=Pulse.Lib.Swap.Spec.fst(514,12-516,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType
          @x4
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0)))
         (HasType
          @x5
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))))
        ;; def=Pulse.Lib.Swap.Spec.fst(515,53-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
        (Valid
         ;; def=Pulse.Lib.Swap.Spec.fst(515,53-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
         (ApplyTT
          @x1
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x2)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
           @x5
           @x4))))
       :qid l_quant_interp_202c758956d4c06616c2271fabc16d1d.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
        (Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 @x0 @x1 @x2 @x3))))
    :qid l_quant_interp_202c758956d4c06616c2271fabc16d1d))
  :named l_quant_interp_202c758956d4c06616c2271fabc16d1d))




; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(515,30-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
       (Tm_abs_b956c2fede98610bf3505d4aa1c17586 @x0 @x1 @x2 @x3 @x4)))
     ;; def=Pulse.Lib.Swap.Spec.fst(515,30-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
     (forall ((@x5 Term))
      (! (implies
        (HasType
         @x5
         (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0)))
        ;; def=Pulse.Lib.Swap.Spec.fst(515,53-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
        (Valid
         ;; def=Pulse.Lib.Swap.Spec.fst(515,53-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
         (ApplyTT
          @x1
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x2)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
           @x5
           @x4))))
       :qid l_quant_interp_ffbb67396655f3d519b164d5bc126674.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
        (Tm_abs_b956c2fede98610bf3505d4aa1c17586 @x0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_ffbb67396655f3d519b164d5bc126674))
  :named l_quant_interp_ffbb67396655f3d519b164d5bc126674))








(declare-fun Tm_refine_839524df17f415c122f40f00685d3fe6 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(522,4-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_839524df17f415c122f40f00685d3fe6))
  :named refinement_kinding_Tm_refine_839524df17f415c122f40f00685d3fe6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(522,4-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=Pulse.Lib.Swap.Spec.fst(523,4-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (Valid
            ;; def=Pulse.Lib.Swap.Spec.fst(523,4-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
            (ApplyTT @x2 @x3)))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6))
  :named refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6))
; haseq for Tm_refine_839524df17f415c122f40f00685d3fe6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(522,4-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1))))
    :qid haseqTm_refine_839524df17f415c122f40f00685d3fe6))
  :named haseqTm_refine_839524df17f415c122f40f00685d3fe6))
; x: nat_up_to n -> Lemma (ensures p x)
(declare-fun Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794 (Term Term) Term)
; kinding_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(521,8-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794))
  :named kinding_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(521,8-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794 @x2 @x3)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794))
; interpretation_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(521,8-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794 @x1 @x2))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(521,8-523,9); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794 @x1 @x2)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794))

; Encoding query formula : forall (n: Prims.pos)
;   (p: (_: Pulse.Lib.Swap.Spec.nat_up_to n -> Prims.prop))
;   (l: Prims.nat)
;   (b: Pulse.Lib.Swap.Spec.bezout n l).
;   (forall (any_result: Prims.pos).
;       b.d == any_result ==>
;       (b.d > 0 ==> b.d >= 0) /\
;       (forall (return_val: Prims.nat).
;           return_val == b.d ==>
;           b.d == return_val ==>
;           (forall (any_result: Type0).
;               Pulse.Lib.Swap.Spec.nat_up_to b.d == any_result ==>
;               (forall (any_result: Prims.pos). b.d == any_result ==> b.d > 0 ==> b.d >= 0) /\
;               (forall (i: Pulse.Lib.Swap.Spec.nat_up_to b.d).
;                   (* - Could not prove post-condition *)
;                   forall (k: Pulse.Lib.Swap.Spec.nat_up_to b.q_n).
;                     (n > 0 ==> n >= 0) /\
;                     (forall (any_result: Prims.pos).
;                         n == any_result ==>
;                         (forall (any_result: Type0).
;                             Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==> i < b.d ==> i < n))) /\
;               (forall (any_result: (_: Pulse.Lib.Swap.Spec.nat_up_to b.d -> Prims.GTot Prims.prop)).
;                   (fun i ->
;                       forall (k: Pulse.Lib.Swap.Spec.nat_up_to b.q_n).
;                         p (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k i)) ==
;                   any_result ==>
;                   (forall (any_result: Prims.prop).
;                       (forall (i: Pulse.Lib.Swap.Spec.nat_up_to b.d)
;                           (k: Pulse.Lib.Swap.Spec.nat_up_to b.q_n).
;                           p (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k i)) ==
;                       any_result ==>
;                       (forall (any_result: Prims.pos).
;                           b.d == any_result ==>
;                           (b.d > 0 ==> b.d >= 0) /\
;                           (forall (return_val: Prims.nat).
;                               return_val == b.d ==>
;                               b.d == return_val ==>
;                               (forall (any_result: Type0).
;                                   Pulse.Lib.Swap.Spec.nat_up_to b.d == any_result ==>
;                                   (forall (any_result: Prims.pos).
;                                       b.d == any_result ==> b.d > 0 ==> b.d >= 0) /\
;                                   (forall (i: Pulse.Lib.Swap.Spec.nat_up_to b.d).
;                                       (* - Could not prove post-condition *)
;                                       forall (k: Pulse.Lib.Swap.Spec.nat_up_to b.q_n).
;                                         (n > 0 ==> n >= 0) /\
;                                         (forall (any_result: Prims.pos).
;                                             n == any_result ==>
;                                             (forall (any_result: Type0).
;                                                 Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==>
;                                                 i < b.d ==> i < n)))))) /\
;                       (forall (_:
;                           Prims.squash (forall (i: Pulse.Lib.Swap.Spec.nat_up_to b.d)
;                                 (k: Pulse.Lib.Swap.Spec.nat_up_to b.q_n).
;                                 p (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k i)))
;                         .
;                           (* - Could not prove post-condition *)
;                           (n > 0 ==> n >= 0) /\
;                           (forall (any_result: Prims.pos).
;                               n == any_result ==>
;                               (forall (any_result: Type0).
;                                   Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==> n > 0 ==> n >= 0
;                               )))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (i: Pulse.Lib.Swap.Spec.nat_up_to b.d) (k: Pulse.Lib.Swap.Spec.nat_up_to b.q_n).
;           p (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k i)) /\
;       (forall (pure_result: Prims.unit).
;           (forall (x: Pulse.Lib.Swap.Spec.nat_up_to n). p x) ==> p pure_result) ==>
;       (n > 0 ==> n >= 0) /\
;       (n > 0 ==> n >= 0) /\
;       (forall (x: Pulse.Lib.Swap.Spec.nat_up_to n).
;           (* - Could not prove post-condition *)
;           forall (p: Prims.pure_post Prims.unit).
;             (forall (pure_result: Prims.unit). p x ==> p pure_result) ==>
;             (forall (any_result: Prims.pos). b.d == any_result ==> b.d > 0 ==> b.d >= 0) /\
;             (forall (any_result: Prims.pos).
;                 b.d == any_result ==>
;                 (b.d > 0 ==> b.d <> 0) /\
;                 (forall (return_val: Prims.nonzero).
;                     return_val == b.d ==>
;                     b.d == return_val ==>
;                     (forall (any_result: Prims.int).
;                         x % b.d == any_result ==>
;                         x % b.d >= 0 /\ x % b.d < b.d /\
;                         (forall (return_val: Pulse.Lib.Swap.Spec.nat_up_to b.d).
;                             return_val == x % b.d ==>
;                             x % b.d == return_val ==>
;                             (forall (ghost_result: Prims.nat).
;                                 x ==
;                                 Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l)
;                                   ghost_result
;                                   (x % b.d) /\
;                                 (forall (k': Prims.nat).
;                                     k' < ghost_result ==>
;                                     ~(x ==
;                                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l)
;                                         k'
;                                         (x % b.d))) ==>
;                                 (forall (pure_result: Prims.unit).
;                                     b.q_n > 0 /\
;                                     Pulse.Lib.Swap.Spec.jump_coverage_strong n l b x < b.q_n ==>
;                                     (n > 0 ==> n >= 0) /\
;                                     (forall (any_result: Prims.pos).
;                                         n == any_result ==>
;                                         (forall (any_result: Type0).
;                                             Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==>
;                                             (return_val < b.d ==> return_val < n) /\
;                                             (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to b.d).
;                                                 return_val == any_result ==>
;                                                 (forall (any_result:
;                                                     Pulse.Lib.Swap.Spec.nat_up_to n).
;                                                     Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                           n
;                                                           l)
;                                                       ghost_result
;                                                       return_val ==
;                                                     any_result ==>
;                                                     (forall (any_result: Prims.prop).
;                                                         p (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                                   n
;                                                                   l)
;                                                               ghost_result
;                                                               return_val) ==
;                                                         any_result ==>
;                                                         p (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                                   n
;                                                                   l)
;                                                               ghost_result
;                                                               return_val) /\
;                                                         (forall (pure_result: Prims.unit).
;                                                             p (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                                       n
;                                                                       l)
;                                                                   ghost_result
;                                                                   return_val) ==>
;                                                             p pure_result))))))))))))) /\
;       (forall (any_result:
;           (x: Pulse.Lib.Swap.Spec.nat_up_to n -> FStar.Pervasives.Lemma (ensures p x))).
;           (n > 0 ==> n >= 0) /\
;           (forall (any_result: Prims.pos).
;               n == any_result ==>
;               (forall (any_result: Type0).
;                   Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       (forall (x: Pulse.Lib.Swap.Spec.nat_up_to n). p x) ==> p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let jump_iter_elim’
(push) ;; push{0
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 (Pulse.Lib.Swap.Spec.bezout @x0 @x2)))
      ;; def=Prims.fst(373,4-419,102); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.pos)
           ;; def=Pulse.Lib.Swap.Spec.fst(189,18-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x4))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
            (>
             (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
             (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(515,25-515,28)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
             (>=
              (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
              (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
               (= @x5 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
               ;; def=Pulse.Lib.Swap.Spec.fst(189,15-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
               (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x5))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_type U_zero))
                  ;; def=Prims.fst(264,22-264,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                  (=
                   (Pulse.Lib.Swap.Spec.nat_up_to
                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                   @x6))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                 (and
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.pos)
                      ;; def=Pulse.Lib.Swap.Spec.fst(189,18-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                      (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x7)
                      ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                      (>
                       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                       (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(515,25-515,28)
                     (or
                      label_2
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                      (>=
                       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                       (BoxInt_proj_0 (BoxInt 0)))))
                    :qid @query.4))
                  ;; def=Pulse.Lib.Swap.Spec.fst(520,1-530,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType
                      @x7
                      (Pulse.Lib.Swap.Spec.nat_up_to
                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                     ;; def=Pulse.Lib.Swap.Spec.fst(515,30-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                     (forall ((@x8 Term))
                      (! (implies
                        (HasType
                         @x8
                         (Pulse.Lib.Swap.Spec.nat_up_to
                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3)))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                        (and
                         (implies
                          ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                          (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(515,71-515,72)
                          (or
                           label_3
                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Prims.pos)
                             ;; def=Pulse.Lib.Swap.Spec.fst(189,15-509,4); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                             (= @x0 @x9))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                            (forall ((@x10 Term))
                             (! (implies
                               (and
                                (HasType @x10 (Tm_type U_zero))
                                ;; def=Pulse.Lib.Swap.Spec.fst(179,4-194,17); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x10)
                                ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                (<
                                 (BoxInt_proj_0 @x7)
                                 (BoxInt_proj_0
                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))))
                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(515,78-515,79)
                               (or
                                label_4
                                ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 @x0))))
                              :qid @query.8)))
                           :qid @query.7))))
                       :qid @query.6)))
                    :qid @query.5))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x3))
                      ;; def=Prims.fst(264,55-264,56); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                      (= (Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 @x3 @x1 @x0 @x2) @x7))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 Prims.prop)
                         ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                         (=
                          (Prims.l_Forall
                           U_zero
                           (Pulse.Lib.Swap.Spec.nat_up_to
                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                           (Tm_abs_4b612d121b94406f3a9e7e6c10e9abe7 @x3 @x1 @x0 @x2))
                          @x8))
                        ;; def=Pulse.Lib.Swap.Spec.fst(520,1-530,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                        (and
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Prims.pos)
                             ;; def=Pulse.Lib.Swap.Spec.fst(189,18-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                             (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x9))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                            (and
                             (implies
                              ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                              (>
                               (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                               (BoxInt_proj_0 (BoxInt 0)))
                              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(513,2-513,7)
                              (or
                               label_5
                               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                               (>=
                                (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                                (BoxInt_proj_0 (BoxInt 0)))))
                             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 Prims.nat)
                                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                 (= @x10 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                                 ;; def=Pulse.Lib.Swap.Spec.fst(189,15-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                 (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x10))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 (Tm_type U_zero))
                                    ;; def=Prims.fst(264,22-264,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                    (=
                                     (Pulse.Lib.Swap.Spec.nat_up_to
                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                                     @x11))
                                   ;; def=Pulse.Lib.Swap.Spec.fst(517,11-519,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                   (and
                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 Prims.pos)
                                        ;; def=Pulse.Lib.Swap.Spec.fst(189,18-515,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                        (=
                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)
                                         @x12)
                                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                        (>
                                         (BoxInt_proj_0
                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                                         (BoxInt_proj_0 (BoxInt 0))))
                                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(513,2-513,7)
                                       (or
                                        label_6
                                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                        (>=
                                         (BoxInt_proj_0
                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                                         (BoxInt_proj_0 (BoxInt 0)))))
                                      :qid @query.14))
                                    ;; def=Pulse.Lib.Swap.Spec.fst(517,11-519,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (HasType
                                        @x12
                                        (Pulse.Lib.Swap.Spec.nat_up_to
                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                                       ;; def=Pulse.Lib.Swap.Spec.fst(513,2-513,7); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (HasType
                                           @x13
                                           (Pulse.Lib.Swap.Spec.nat_up_to
                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3)))
                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                          (and
                                           (implies
                                            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(515,71-515,72)
                                            (or
                                             label_7
                                             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType @x14 Prims.pos)
                                               ;; def=Pulse.Lib.Swap.Spec.fst(189,15-509,4); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                               (= @x0 @x14))
                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                              (forall ((@x15 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x15 (Tm_type U_zero))
                                                  ;; def=Pulse.Lib.Swap.Spec.fst(179,4-194,17); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                                  (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x15)
                                                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                                  (<
                                                   (BoxInt_proj_0 @x12)
                                                   (BoxInt_proj_0
                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                     @x3))))
                                                 ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(515,78-515,79)
                                                 (or
                                                  label_8
                                                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                                  (< (BoxInt_proj_0 @x12) (BoxInt_proj_0 @x0))))
                                                :qid @query.18)))
                                             :qid @query.17))))
                                         :qid @query.16)))
                                      :qid @query.15))))
                                  :qid @query.13)))
                               :qid @query.12))))
                           :qid @query.11))
                         ;; def=Pulse.Lib.Swap.Spec.fst(520,1-530,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                         (forall ((@x9 Term))
                          (! (implies
                            (HasType
                             @x9
                             (Tm_refine_2143ecdc0b6ea8094ceed004445e75ae @x3 @x1 @x0 @x2))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                            (and
                             (implies
                              ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                              (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(518,25-518,26)
                              (or
                               label_9
                               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 Prims.pos)
                                 ;; def=Pulse.Lib.Swap.Spec.fst(189,15-509,4); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                 (= @x0 @x10))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 (Tm_type U_zero))
                                    ;; def=Prims.fst(264,22-264,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                    (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x11)
                                    ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(518,25-518,26)
                                   (or
                                    label_10
                                    ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                                  :qid @query.21)))
                               :qid @query.20))))
                           :qid @query.19))))
                       :qid @query.10)))
                    :qid @query.9))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Swap.Spec.fst(514,12-516,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (forall ((@x5 Term) (@x6 Term))
            (! (implies
              (and
               (HasType
                @x5
                (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
               (HasType
                @x6
                (Pulse.Lib.Swap.Spec.nat_up_to
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3))))
              ;; def=Pulse.Lib.Swap.Spec.fst(515,53-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
              (Valid
               ;; def=Pulse.Lib.Swap.Spec.fst(515,53-515,80); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
               (ApplyTT
                @x1
                (Pulse.Lib.Swap.Spec.iter_fun
                 U_zero
                 (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                 (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x2)
                 @x6
                 @x5))))
             :qid @query.23))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_11 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(517,11-519,3); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
                  ;; def=Pulse.Lib.Swap.Spec.fst(518,30-518,33); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                  (or
                   label_12
                   ;; def=Pulse.Lib.Swap.Spec.fst(518,30-518,33); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                   (Valid
                    ;; def=Pulse.Lib.Swap.Spec.fst(518,30-518,33); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                    (ApplyTT @x1 @x6))))
                 :qid @query.25)))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                (ApplyTT @x4 @x5)))
             :qid @query.24)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(521,18-521,19)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(521,18-521,19)
            (or
             label_13
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(521,18-521,19)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (implies
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(521,18-521,19)
            (or
             label_14
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Pulse.Lib.Swap.Spec.fst(520,1-530,28); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
              ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (or label_15 (HasType @x7 Prims.unit))
                      ;; def=Pulse.Lib.Swap.Spec.fst(523,4-523,9); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                      (or
                       label_16
                       ;; def=Pulse.Lib.Swap.Spec.fst(523,4-523,9); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                       (Valid
                        ;; def=Pulse.Lib.Swap.Spec.fst(523,4-523,9); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                        (ApplyTT @x1 @x5))))
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                      (ApplyTT @x6 @x7)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                       (ApplyTT @x6 @x7)))
                    :qid @query.28)))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                 (and
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.pos)
                      ;; def=Pulse.Lib.Swap.Spec.fst(189,18-525,25); use=Pulse.Lib.Swap.Spec.fst(525,12-525,25)
                      (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x7)
                      ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(525,22-525,25)
                      (>
                       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                       (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(525,22-525,25)
                     (or
                      label_17
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(525,22-525,25)
                      (>=
                       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                       (BoxInt_proj_0 (BoxInt 0)))))
                    :qid @query.29))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.pos)
                      ;; def=Prims.fst(659,23-659,30); use=Pulse.Lib.Swap.Spec.fst(525,30-525,35)
                      (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x7))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                     (and
                      (implies
                       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(525,32-525,35)
                       (>
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                        (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(525,32-525,35)
                       (or
                        label_18
                        ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(525,32-525,35)
                        (not (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) (BoxInt 0)))))
                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.nonzero)
                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                          (= @x8 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                          ;; def=Pulse.Lib.Swap.Spec.fst(524,3-528,41); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                          (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x8))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Prims.int)
                             ;; def=Pulse.Lib.Swap.Spec.fst(525,12-525,35); use=Pulse.Lib.Swap.Spec.fst(525,12-525,35)
                             (=
                              (Prims.op_Modulus
                               @x5
                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                              @x9))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                            (and
                             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(525,28-525,35)
                             (or
                              label_19
                              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(525,28-525,35)
                              (>=
                               (BoxInt_proj_0
                                (Prims.op_Modulus
                                 @x5
                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                               (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(525,28-525,35)
                             (or
                              label_20
                              ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(525,28-525,35)
                              (<
                               (BoxInt_proj_0
                                (Prims.op_Modulus
                                 @x5
                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                               (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))))
                             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x10
                                  (Pulse.Lib.Swap.Spec.nat_up_to
                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                 (=
                                  @x10
                                  (Prims.op_Modulus
                                   @x5
                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                                 ;; def=Pulse.Lib.Swap.Spec.fst(525,8-525,35); use=Pulse.Lib.Swap.Spec.fst(525,8-525,35)
                                 (=
                                  (Prims.op_Modulus
                                   @x5
                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                                  @x10))
                                ;; def=Prims.fst(453,36-453,100); use=Pulse.Lib.Swap.Spec.fst(526,13-526,33)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 Prims.nat)
                                    ;; def=Pulse.Lib.Swap.Spec.fst(345,4-345,40); use=Pulse.Lib.Swap.Spec.fst(526,13-526,33)
                                    (=
                                     @x5
                                     (Pulse.Lib.Swap.Spec.iter_fun
                                      U_zero
                                      (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                      (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x2)
                                      @x11
                                      (Prims.op_Modulus
                                       @x5
                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))))
                                    ;; def=Pulse.Lib.Swap.Spec.fst(346,4-346,79); use=Pulse.Lib.Swap.Spec.fst(526,13-526,33)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 Prims.nat)
                                        ;; def=Pulse.Lib.Swap.Spec.fst(346,24-346,30); use=Pulse.Lib.Swap.Spec.fst(526,13-526,33)
                                        (< (BoxInt_proj_0 @x12) (BoxInt_proj_0 @x11)))
                                       ;; def=Pulse.Lib.Swap.Spec.fst(346,35-346,78); use=Pulse.Lib.Swap.Spec.fst(526,13-526,33)
                                       (not
                                        ;; def=Pulse.Lib.Swap.Spec.fst(346,38-346,77); use=Pulse.Lib.Swap.Spec.fst(526,13-526,33)
                                        (=
                                         @x5
                                         (Pulse.Lib.Swap.Spec.iter_fun
                                          U_zero
                                          (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                          (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x2)
                                          @x12
                                          (Prims.op_Modulus
                                           @x5
                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))))))
                                      :qid @query.35)))
                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(527,4-527,30)
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (and
                                       (HasType @x12 Prims.unit)
                                       ;; def=Pulse.Lib.Swap.Spec.fst(379,3-379,12); use=Pulse.Lib.Swap.Spec.fst(527,4-527,30)
                                       (>
                                        (BoxInt_proj_0
                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3))
                                        (BoxInt_proj_0 (BoxInt 0)))
                                       ;; def=Pulse.Lib.Swap.Spec.fst(380,4-380,40); use=Pulse.Lib.Swap.Spec.fst(527,4-527,30)
                                       (<
                                        (BoxInt_proj_0
                                         (Pulse.Lib.Swap.Spec.jump_coverage_strong @x0 @x2 @x3 @x5))
                                        (BoxInt_proj_0
                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3))))
                                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                      (and
                                       (implies
                                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(528,30-528,31)
                                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(528,30-528,31)
                                        (or
                                         label_21
                                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(528,30-528,31)
                                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType @x13 Prims.pos)
                                           ;; def=Pulse.Lib.Swap.Spec.fst(189,15-509,4); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                           (= @x0 @x13))
                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (HasType @x14 (Tm_type U_zero))
                                              ;; def=Pulse.Lib.Swap.Spec.fst(179,4-194,17); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                              (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x14))
                                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                             (and
                                              (implies
                                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(528,38-528,39)
                                               (<
                                                (BoxInt_proj_0 @x10)
                                                (BoxInt_proj_0
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                  @x3)))
                                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(528,38-528,39)
                                               (or
                                                label_22
                                                ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(528,38-528,39)
                                                (< (BoxInt_proj_0 @x10) (BoxInt_proj_0 @x0))))
                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                              (forall ((@x15 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x15
                                                   (Pulse.Lib.Swap.Spec.nat_up_to
                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                     @x3)))
                                                  ;; def=Pulse.Lib.Swap.Spec.fst(182,3-525,9); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                                  (= @x10 @x15))
                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                                 (forall ((@x16 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x16
                                                      (Pulse.Lib.Swap.Spec.nat_up_to @x0))
                                                     ;; def=Pulse.Lib.Swap.Spec.fst(524,3-528,41); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                                     (=
                                                      (Pulse.Lib.Swap.Spec.iter_fun
                                                       U_zero
                                                       (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                       (ApplyTT
                                                        (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0)
                                                        @x2)
                                                       @x11
                                                       @x10)
                                                      @x16))
                                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                                    (forall ((@x17 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x17 Prims.prop)
                                                        ;; def=Prims.fst(620,13-620,14); use=Pulse.Lib.Swap.Spec.fst(524,3-528,41)
                                                        (=
                                                         (ApplyTT
                                                          @x1
                                                          (Pulse.Lib.Swap.Spec.iter_fun
                                                           U_zero
                                                           (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                           (ApplyTT
                                                            (ApplyTT
                                                             Pulse.Lib.Swap.Spec.jump@tok
                                                             @x0)
                                                            @x2)
                                                           @x11
                                                           @x10))
                                                         @x17))
                                                       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                       (and
                                                        ;; def=Pulse.Lib.Swap.Spec.fst(528,11-528,41); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                        (or
                                                         label_23
                                                         ;; def=Pulse.Lib.Swap.Spec.fst(528,11-528,41); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                         (Valid
                                                          ;; def=Pulse.Lib.Swap.Spec.fst(528,11-528,41); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                          (ApplyTT
                                                           @x1
                                                           (Pulse.Lib.Swap.Spec.iter_fun
                                                            U_zero
                                                            (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                            (ApplyTT
                                                             (ApplyTT
                                                              Pulse.Lib.Swap.Spec.jump@tok
                                                              @x0)
                                                             @x2)
                                                            @x11
                                                            @x10))))
                                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                        (forall ((@x18 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x18 Prims.unit)
                                                            ;; def=Pulse.Lib.Swap.Spec.fst(528,11-528,41); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                            (Valid
                                                             ;; def=Pulse.Lib.Swap.Spec.fst(528,11-528,41); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                             (ApplyTT
                                                              @x1
                                                              (Pulse.Lib.Swap.Spec.iter_fun
                                                               U_zero
                                                               (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 Pulse.Lib.Swap.Spec.jump@tok
                                                                 @x0)
                                                                @x2)
                                                               @x11
                                                               @x10))))
                                                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                           (Valid
                                                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(528,4-528,10)
                                                            (ApplyTT @x6 @x18)))
                                                          :qid @query.42))))
                                                      :qid @query.41)))
                                                   :qid @query.40)))
                                                :qid @query.39))))
                                            :qid @query.38)))
                                         :qid @query.37))))
                                     :qid @query.36)))
                                  :qid @query.34)))
                               :qid @query.33))))
                           :qid @query.32)))
                        :qid @query.31))))
                    :qid @query.30))))
                :qid @query.27)))
             :qid @query.26))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 (Tm_arrow_459cdb42a61f10cf3208d27d1bc9d794 @x0 @x1))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(521,18-521,19)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(521,18-521,19)
                (or
                 label_24
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(521,18-521,19)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 Prims.pos)
                   ;; def=Pulse.Lib.Swap.Spec.fst(189,15-509,4); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                   (= @x0 @x6))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Tm_type U_zero))
                      ;; def=FStar.Classical.fsti(196,19-196,20); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
                      (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x7))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(530,12-530,24)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 Prims.unit)
                         ;; def=FStar.Classical.fsti(197,12-197,32); use=Pulse.Lib.Swap.Spec.fst(530,12-530,24)
                         (forall ((@x9 Term))
                          (! (implies
                            (HasType @x9 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
                            ;; def=FStar.Classical.fsti(197,28-197,31); use=Pulse.Lib.Swap.Spec.fst(530,12-530,24)
                            (Valid
                             ;; def=FStar.Classical.fsti(197,28-197,31); use=Pulse.Lib.Swap.Spec.fst(530,12-530,24)
                             (ApplyTT @x1 @x9)))
                           :qid @query.47)))
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(530,12-530,24)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(530,12-530,24)
                         (ApplyTT @x4 @x8)))
                       :qid @query.46)))
                    :qid @query.45)))
                 :qid @query.44))))
             :qid @query.43))))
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
(echo "label_24")
(echo "label_23")
(echo "label_22")
(echo "label_21")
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_iter_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: nat_up_to n -> prop
(declare-fun Tm_arrow_d004c5260bd589248b833b19369763d2 (Term) Term)
; kinding_Tm_arrow_d004c5260bd589248b833b19369763d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(510,6-510,25); use=Pulse.Lib.Swap.Spec.fst(510,6-510,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named kinding_Tm_arrow_d004c5260bd589248b833b19369763d2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(510,6-510,25); use=Pulse.Lib.Swap.Spec.fst(510,6-510,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_d004c5260bd589248b833b19369763d2))
; interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(510,6-510,25); use=Pulse.Lib.Swap.Spec.fst(510,6-510,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(510,6-510,25); use=Pulse.Lib.Swap.Spec.fst(510,6-510,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (p: (_: Pulse.Lib.Swap.Spec.nat_up_to n -> Prims.prop)) (l: Prims.nat).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let jump_iter_elim’
(push) ;; push{0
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(510,16-510,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0))
           (HasType @x2 Prims.nat)
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(512,13-512,14)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(520,1-530,28)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_iter_elim, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos)
;   (l: Prims.nat)
;   (sq: Prims.squash (l < n))
;   (idx: Pulse.Lib.Swap.Spec.nat_up_to n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Swap.Spec.jump n l idx ==
;         (match idx + l >= n with
;           | true -> idx - (n - l)
;           | _ -> idx + l) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.nat).
;         (forall (x: Prims.nat). {:pattern Prims.guard_free (k x)}
;             ((match idx + l >= n with
;                 | true -> idx - (n - l)
;                 | _ -> idx + l) ==
;               x ==>
;               idx < n /\
;               (forall (pure_result: Prims.unit).
;                   idx % n == idx ==>
;                   x < n /\
;                   (forall (pure_result: Prims.unit).
;                       x % n == x ==>
;                       (forall (pure_result: Prims.unit).
;                           (idx + l + -1 * n) % n = (idx + l) % n ==> p pure_result)))) ==>
;             k x) ==>
;         (idx + l >= n == true ==>
;           idx - (n - l) >= 0 /\
;           (forall (return_val: Prims.nat). return_val == idx - (n - l) ==> k return_val)) /\
;         (~(idx + l >= n = true) ==>
;           (forall (b: Prims.bool).
;               idx + l >= n == b ==>
;               idx + l >= 0 /\
;               (forall (return_val: Prims.nat). return_val == idx + l ==> k return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let jump_if’
(push) ;; push{0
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Prims.squash (Prims.b2t (Prims.op_LessThan @x1 @x0))))
       (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.Swap.Spec.fst(538,2-538,69); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
              (or
               label_2
               ;; def=Pulse.Lib.Swap.Spec.fst(538,2-538,69); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
               (=
                (Pulse.Lib.Swap.Spec.jump @x0 @x1 @x3)
                (let ((@lb6 (Prims.op_GreaterThanOrEqual (Prims.op_Addition @x3 @x1) @x0)))
                 (ite
                  (= @lb6 (BoxBool true))
                  (Prims.op_Subtraction @x3 (Prims.op_Subtraction @x0 @x1))
                  (Prims.op_Addition @x3 @x1))))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Prims.pure_post U_zero Prims.nat))
             ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
             (forall ((@x6 Term))
              (! (implies
                (implies
                 ;; def=Pulse.Lib.Swap.Spec.fst(539,6-539,62); use=Pulse.Lib.Swap.Spec.fst(539,6-539,62)
                 (=
                  (let ((@lb7 (Prims.op_GreaterThanOrEqual (Prims.op_Addition @x3 @x1) @x0)))
                   (ite
                    (= @lb7 (BoxBool true))
                    (Prims.op_Subtraction @x3 (Prims.op_Subtraction @x0 @x1))
                    (Prims.op_Addition @x3 @x1)))
                  @x6)
                 ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(540,2-540,11)
                 (and
                  ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(540,2-540,11)
                  (or
                   label_3
                   ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(540,2-540,11)
                   (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0)))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(540,2-540,11)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.unit)
                      ;; def=FStar.Math.Lemmas.fsti(187,64-187,74); use=Pulse.Lib.Swap.Spec.fst(540,2-540,11)
                      (= (Prims.op_Modulus @x3 @x0) @x3))
                     ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(541,2-541,11)
                     (and
                      ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(541,2-541,11)
                      (or
                       label_4
                       ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(541,2-541,11)
                       (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x0)))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(541,2-541,11)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.unit)
                          ;; def=FStar.Math.Lemmas.fsti(187,64-187,74); use=Pulse.Lib.Swap.Spec.fst(541,2-541,11)
                          (= (Prims.op_Modulus @x6 @x0) @x6))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(542,2-542,16)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Prims.unit)
                             ;; def=FStar.Math.Lemmas.fsti(193,51-193,76); use=Pulse.Lib.Swap.Spec.fst(542,2-542,16)
                             (=
                              (Prims.op_Modulus
                               (Prims.op_Addition
                                (Prims.op_Addition @x3 @x1)
                                (Prims.op_Star (BoxInt -1) @x0))
                               @x0)
                              (Prims.op_Modulus (Prims.op_Addition @x3 @x1) @x0)))
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(542,2-542,16)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(542,2-542,16)
                             (ApplyTT @x4 @x9)))
                           :qid @query.7)))
                        :qid @query.6))))
                    :qid @query.5))))
                ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                 (ApplyTT @x5 @x6)))
               :weight 0
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
            (and
             (implies
              ;; def=Pulse.Lib.Swap.Spec.fst(539,17-539,29); use=Pulse.Lib.Swap.Spec.fst(539,17-539,29)
              (= (Prims.op_GreaterThanOrEqual (Prims.op_Addition @x3 @x1) @x0) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
              (and
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(539,35-539,48)
               (or
                label_5
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(539,35-539,48)
                (>=
                 (BoxInt_proj_0 (Prims.op_Subtraction @x3 (Prims.op_Subtraction @x0 @x1)))
                 (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 Prims.nat)
                   ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                   (= @x6 (Prims.op_Subtraction @x3 (Prims.op_Subtraction @x0 @x1))))
                  ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                   (ApplyTT @x5 @x6)))
                 :qid @query.8))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
              (not
               ;; def=Pulse.Lib.Swap.Spec.fst(539,17-539,29); use=Pulse.Lib.Swap.Spec.fst(539,17-539,29)
               (= (Prims.op_GreaterThanOrEqual (Prims.op_Addition @x3 @x1) @x0) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.bool)
                  ;; def=Pulse.Lib.Swap.Spec.fst(539,17-539,61); use=Pulse.Lib.Swap.Spec.fst(539,17-539,61)
                  (= (Prims.op_GreaterThanOrEqual (Prims.op_Addition @x3 @x1) @x0) @x6))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                 (and
                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(539,54-539,61)
                  (or
                   label_6
                   ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(539,54-539,61)
                   (>= (BoxInt_proj_0 (Prims.op_Addition @x3 @x1)) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.nat)
                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                      (= @x7 (Prims.op_Addition @x3 @x1)))
                     ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                     (Valid
                      ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
                      (ApplyTT @x5 @x7)))
                    :qid @query.10))))
                :qid @query.9)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_if, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (l: Prims.nat) (sq: Prims.squash (l < n)).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let jump_if’
(push) ;; push{0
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Prims.squash (Prims.b2t (Prims.op_LessThan @x1 @x0))))
       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(536,18-536,19)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(539,1-542,33)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_if, 2)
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
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (n: Prims.pos)
;   (l: Prims.nat)
;   (b: Pulse.Lib.Swap.Spec.bezout n l)
;   (x: Pulse.Lib.Swap.Spec.nat_up_to n).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: Type0).
;               Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==> n > 0 ==> n >= 0))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) b.q_n x == x ==> p pure_result
;       ) ==>
;       (forall (any_result: Prims.nat).
;           b.q_n == any_result ==>
;           (b.q_n >= 0 ==> b.q_n > 0) /\
;           (forall (return_val: Prims.pos).
;               return_val == b.q_n ==>
;               b.q_n == return_val ==>
;               (forall (pure_result: Prims.unit).
;                   1 * b.q_n % b.q_n == 0 ==>
;                   (forall (any_result: Prims.nat).
;                       b.q_n == any_result ==>
;                       (forall (pure_result: Prims.unit).
;                           b.q_n > 0 /\
;                           Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l)
;                             (b.q_n % b.q_n)
;                             x ==
;                           Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) b.q_n x ==>
;                           p pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let jump_iter_q’
(push) ;; push{0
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
       (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Swap.Spec.fst(553,2-554,31); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(548,16-548,17)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 Prims.pos)
               ;; def=Pulse.Lib.Swap.Spec.fst(189,15-545,4); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
               (= @x0 @x5))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_type U_zero))
                  ;; def=Prims.fst(160,31-160,32); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                  (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x6)
                  ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(551,19-551,20)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_3 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(550,11-552,3); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
               (or
                label_4
                ;; def=Pulse.Lib.Swap.Spec.fst(550,11-552,3); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                (=
                 (Pulse.Lib.Swap.Spec.iter_fun
                  U_zero
                  (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                  (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
                  @x3)
                 @x3)))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                (ApplyTT @x4 @x5)))
             :qid @query.5)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.nat)
              ;; def=FStar.Math.Lemmas.fsti(211,30-211,33); use=Pulse.Lib.Swap.Spec.fst(553,2-553,24)
              (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2) @x5))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
             (and
              (implies
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(553,19-553,24)
               (>=
                (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(553,19-553,24)
               (or
                label_5
                ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(553,19-553,24)
                (>
                 (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                 (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.pos)
                  ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                  (= @x6 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                  ;; def=FStar.Math.Lemmas.fsti(211,28-211,29); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                  (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2) @x6))
                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(553,2-553,16)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.unit)
                     ;; def=FStar.Math.Lemmas.fsti(211,43-211,61); use=Pulse.Lib.Swap.Spec.fst(553,2-553,16)
                     (=
                      (Prims.op_Modulus
                       (Prims.op_Star
                        (BoxInt 1)
                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                      (BoxInt 0)))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.nat)
                        ;; def=Pulse.Lib.Swap.Spec.fst(357,3-554,31); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
                        (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2) @x8))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(554,2-554,17)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 Prims.unit)
                           ;; def=Pulse.Lib.Swap.Spec.fst(360,4-360,13); use=Pulse.Lib.Swap.Spec.fst(554,2-554,17)
                           (>
                            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                            (BoxInt_proj_0 (BoxInt 0)))
                           ;; def=Pulse.Lib.Swap.Spec.fst(361,4-361,64); use=Pulse.Lib.Swap.Spec.fst(554,2-554,17)
                           (=
                            (Pulse.Lib.Swap.Spec.iter_fun
                             U_zero
                             (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                             (Prims.op_Modulus
                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                             @x3)
                            (Pulse.Lib.Swap.Spec.iter_fun
                             U_zero
                             (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
                             @x3)))
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(554,2-554,17)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(554,2-554,17)
                           (ApplyTT @x4 @x9)))
                         :qid @query.10)))
                      :qid @query.9)))
                   :qid @query.8)))
                :qid @query.7))))
            :qid @query.6)))
         :qid @query.4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_iter_q, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (l: Prims.nat).
;   (n > 0 ==> n >= 0) /\
;   (forall (b: Pulse.Lib.Swap.Spec.bezout n l).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let jump_iter_q’
(push) ;; push{0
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.nat))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(547,13-547,14)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(548,16-548,17)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(553,2-554,31)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_iter_q, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___630 () Universe)
; t : Type (Type)
(declare-fun x_5550b5fe38b0172f09556da861fe7f93_1 () Term)
; binder_x_5550b5fe38b0172f09556da861fe7f93_1
;;; Fact-ids: 
(assert
 (! (HasType x_5550b5fe38b0172f09556da861fe7f93_1 (Tm_type uu___630))
  :named binder_x_5550b5fe38b0172f09556da861fe7f93_1))
; f : _: t -> Prims.GTot t (_: t -> Prims.GTot t)
(declare-fun x_393d3cb9f559f5c72fb27b019a531a60_2 () Term)
; _: t -> Prims.GTot t
(declare-fun Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763 (Universe) Term)
; kinding_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(557,4-557,5); use=Pulse.Lib.Swap.Spec.fst(558,7-558,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763 @u0) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763))
  :named kinding_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(557,4-557,5); use=Pulse.Lib.Swap.Spec.fst(558,7-558,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763 @u2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763))
; interpretation_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(557,4-557,5); use=Pulse.Lib.Swap.Spec.fst(558,7-558,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763 @u1))
     ;; def=Pulse.Lib.Swap.Spec.fst(557,4-557,5); use=Pulse.Lib.Swap.Spec.fst(558,7-558,18)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 x_5550b5fe38b0172f09556da861fe7f93_1)
        (HasType (ApplyTT @x0 @x2) x_5550b5fe38b0172f09556da861fe7f93_1))
       :pattern ((ApplyTT @x0 @x2))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763 @u1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763))
; binder_x_393d3cb9f559f5c72fb27b019a531a60_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_393d3cb9f559f5c72fb27b019a531a60_2
   (Tm_ghost_arrow_fde8fb60c37e7f600eea8c402e8fa763 uu___630))
  :named binder_x_393d3cb9f559f5c72fb27b019a531a60_2))
; n1 : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_3 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_3 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3))
; n2 : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_4 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_4
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_4 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_4))
; x : t (t)
(declare-fun x_9f5cad8a5aa9bcacb95a2cda52194fa0_5 () Term)
; binder_x_9f5cad8a5aa9bcacb95a2cda52194fa0_5
;;; Fact-ids: 
(assert
 (! (HasType x_9f5cad8a5aa9bcacb95a2cda52194fa0_5 x_5550b5fe38b0172f09556da861fe7f93_1)
  :named binder_x_9f5cad8a5aa9bcacb95a2cda52194fa0_5))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Swap.Spec.iter_fun_add (Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Swap.Spec.iter_fun_add@tok (Universe) Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_3c952874067f99792554cf0371ab7325 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(560,3-566,39); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_3c952874067f99792554cf0371ab7325 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3c952874067f99792554cf0371ab7325 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3c952874067f99792554cf0371ab7325))
  :named refinement_kinding_Tm_refine_3c952874067f99792554cf0371ab7325))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(560,3-566,39); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c952874067f99792554cf0371ab7325 @u2))
     (and
      (HasTypeFuel @u0 @x1 x_5550b5fe38b0172f09556da861fe7f93_1)
      ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
      ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_4 (BoxInt 1))
        x_bb4e1c9af0265270f8e7a5f250f730e2_4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c952874067f99792554cf0371ab7325 @u2)))
    :qid refinement_interpretation_Tm_refine_3c952874067f99792554cf0371ab7325))
  :named refinement_interpretation_Tm_refine_3c952874067f99792554cf0371ab7325))
; haseq for Tm_refine_3c952874067f99792554cf0371ab7325
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(560,3-566,39); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3c952874067f99792554cf0371ab7325 @u0)))
     (Valid (Prims.hasEq @u0 x_5550b5fe38b0172f09556da861fe7f93_1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_3c952874067f99792554cf0371ab7325 @u0))))
    :qid haseqTm_refine_3c952874067f99792554cf0371ab7325))
  :named haseqTm_refine_3c952874067f99792554cf0371ab7325))
; Encoding query formula : (forall (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     forall (any_result: t).
;       Pulse.Lib.Swap.Spec.iter_fun f n1 (Pulse.Lib.Swap.Spec.iter_fun f n2 x) == any_result ==>
;       n1 + n2 >= 0) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Swap.Spec.iter_fun f n1 (Pulse.Lib.Swap.Spec.iter_fun f n2 x) ==
;         Pulse.Lib.Swap.Spec.iter_fun f (n1 + n2) x ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (n2 = 0 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(n2 = 0 = true) ==>
;           (forall (b: Prims.bool).
;               n2 = 0 == b ==>
;               n2 - 1 >= 0 /\
;               (forall (return_val: Prims.nat).
;                   return_val == n2 - 1 ==>
;                   (forall (any_result: t).
;                       f x == any_result ==>
;                       n2 - 1 << n2 /\
;                       (forall (return_val: x: t{n2 - 1 << n2}).
;                           return_val == f x ==>
;                           f x == return_val ==>
;                           (forall (pure_result: Prims.unit).
;                               Pulse.Lib.Swap.Spec.iter_fun f
;                                 n1
;                                 (Pulse.Lib.Swap.Spec.iter_fun f (n2 - 1) (f x)) ==
;                               Pulse.Lib.Swap.Spec.iter_fun f (n1 + (n2 - 1)) (f x) ==>
;                               k pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iter_fun_add’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 x_5550b5fe38b0172f09556da861fe7f93_1)
           ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
           (=
            (Pulse.Lib.Swap.Spec.iter_fun
             uu___630
             x_5550b5fe38b0172f09556da861fe7f93_1
             x_393d3cb9f559f5c72fb27b019a531a60_2
             x_bb4e1c9af0265270f8e7a5f250f730e2_3
             (Pulse.Lib.Swap.Spec.iter_fun
              uu___630
              x_5550b5fe38b0172f09556da861fe7f93_1
              x_393d3cb9f559f5c72fb27b019a531a60_2
              x_bb4e1c9af0265270f8e7a5f250f730e2_4
              x_9f5cad8a5aa9bcacb95a2cda52194fa0_5))
            @x1))
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(562,58-562,67)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
           (>=
            (BoxInt_proj_0
             (Prims.op_Addition
              x_bb4e1c9af0265270f8e7a5f250f730e2_3
              x_bb4e1c9af0265270f8e7a5f250f730e2_4))
            (BoxInt_proj_0 (BoxInt 0)))))
         :qid @query.1)))
      :qid @query))
    ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            ;; def=Pulse.Lib.Swap.Spec.fst(562,11-562,70); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
            (or
             label_3
             ;; def=Pulse.Lib.Swap.Spec.fst(562,11-562,70); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
             (=
              (Pulse.Lib.Swap.Spec.iter_fun
               uu___630
               x_5550b5fe38b0172f09556da861fe7f93_1
               x_393d3cb9f559f5c72fb27b019a531a60_2
               x_bb4e1c9af0265270f8e7a5f250f730e2_3
               (Pulse.Lib.Swap.Spec.iter_fun
                uu___630
                x_5550b5fe38b0172f09556da861fe7f93_1
                x_393d3cb9f559f5c72fb27b019a531a60_2
                x_bb4e1c9af0265270f8e7a5f250f730e2_4
                x_9f5cad8a5aa9bcacb95a2cda52194fa0_5))
              (Pulse.Lib.Swap.Spec.iter_fun
               uu___630
               x_5550b5fe38b0172f09556da861fe7f93_1
               x_393d3cb9f559f5c72fb27b019a531a60_2
               (Prims.op_Addition
                x_bb4e1c9af0265270f8e7a5f250f730e2_3
                x_bb4e1c9af0265270f8e7a5f250f730e2_4)
               x_9f5cad8a5aa9bcacb95a2cda52194fa0_5))))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
             (ApplyTT @x0 @x1)))
          :qid @query.3)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.5)))
          ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
          (and
           (implies
            ;; def=Pulse.Lib.Swap.Spec.fst(564,5-564,11); use=Pulse.Lib.Swap.Spec.fst(564,5-564,11)
            (=
             (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_4 (BoxInt 0))
             (BoxBool true))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                (ApplyTT @x1 @x2)))
              :qid @query.6)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
            (not
             ;; def=Pulse.Lib.Swap.Spec.fst(564,5-564,11); use=Pulse.Lib.Swap.Spec.fst(564,5-564,11)
             (=
              (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_4 (BoxInt 0))
              (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.bool)
                ;; def=Pulse.Lib.Swap.Spec.fst(564,5-566,39); use=Pulse.Lib.Swap.Spec.fst(564,5-566,39)
                (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_4 (BoxInt 0)) @x2))
               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
               (and
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(566,25-566,33)
                (or
                 label_4
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(566,25-566,33)
                 (>=
                  (BoxInt_proj_0
                   (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_4 (BoxInt 1)))
                  (BoxInt_proj_0 (BoxInt 0))))
                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.nat)
                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                    (= @x3 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_4 (BoxInt 1))))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 x_5550b5fe38b0172f09556da861fe7f93_1)
                       ;; def=Pulse.Lib.Swap.Spec.fst(560,3-566,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                       (=
                        (ApplyTT
                         x_393d3cb9f559f5c72fb27b019a531a60_2
                         x_9f5cad8a5aa9bcacb95a2cda52194fa0_5)
                        @x4))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                      (and
                       ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(566,34-566,39)
                       (or
                        label_5
                        ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(566,34-566,39)
                        (Valid
                         ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(566,34-566,39)
                         (Prims.precedes
                          U_zero
                          U_zero
                          Prims.nat
                          Prims.nat
                          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_4 (BoxInt 1))
                          x_bb4e1c9af0265270f8e7a5f250f730e2_4)))
                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_3c952874067f99792554cf0371ab7325 uu___630))
                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                           (=
                            @x5
                            (ApplyTT
                             x_393d3cb9f559f5c72fb27b019a531a60_2
                             x_9f5cad8a5aa9bcacb95a2cda52194fa0_5))
                           ;; def=Pulse.Lib.Swap.Spec.fst(560,3-566,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
                           (=
                            (ApplyTT
                             x_393d3cb9f559f5c72fb27b019a531a60_2
                             x_9f5cad8a5aa9bcacb95a2cda52194fa0_5)
                            @x5))
                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.unit)
                              ;; def=Pulse.Lib.Swap.Spec.fst(562,11-562,70); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
                              (=
                               (Pulse.Lib.Swap.Spec.iter_fun
                                uu___630
                                x_5550b5fe38b0172f09556da861fe7f93_1
                                x_393d3cb9f559f5c72fb27b019a531a60_2
                                x_bb4e1c9af0265270f8e7a5f250f730e2_3
                                (Pulse.Lib.Swap.Spec.iter_fun
                                 uu___630
                                 x_5550b5fe38b0172f09556da861fe7f93_1
                                 x_393d3cb9f559f5c72fb27b019a531a60_2
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                  (BoxInt 1))
                                 (ApplyTT
                                  x_393d3cb9f559f5c72fb27b019a531a60_2
                                  x_9f5cad8a5aa9bcacb95a2cda52194fa0_5)))
                               (Pulse.Lib.Swap.Spec.iter_fun
                                uu___630
                                x_5550b5fe38b0172f09556da861fe7f93_1
                                x_393d3cb9f559f5c72fb27b019a531a60_2
                                (Prims.op_Addition
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_3
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_4
                                  (BoxInt 1)))
                                (ApplyTT
                                 x_393d3cb9f559f5c72fb27b019a531a60_2
                                 x_9f5cad8a5aa9bcacb95a2cda52194fa0_5))))
                             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(566,7-566,19)
                              (ApplyTT @x1 @x6)))
                            :qid @query.11)))
                         :qid @query.10))))
                     :qid @query.9)))
                  :qid @query.8))))
              :qid @query.7)))))
         :qid @query.4)))
      :qid @query.2))))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.iter_fun_add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___630 () Universe)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(560,3-566,39); use=Pulse.Lib.Swap.Spec.fst(560,3-566,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8))
  :named refinement_kinding_Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(560,3-566,39); use=Pulse.Lib.Swap.Spec.fst(560,3-566,39)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
      ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(564,2-566,39); use=Pulse.Lib.Swap.Spec.fst(564,2-566,39)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8))
  :named refinement_interpretation_Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8))
; haseq for Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(560,3-566,39); use=Pulse.Lib.Swap.Spec.fst(560,3-566,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e9a72f9e11861aab02eb5719f0e0e4d8))
  :named haseqTm_refine_e9a72f9e11861aab02eb5719f0e0e4d8))

; Encoding query formula : forall (t: Type) (f: (_: t -> Prims.GTot t)) (n1: Prims.nat) (n2: Prims.nat) (x: t) (t: Type)
;   (f: (_: t -> Prims.GTot t)) (n1: Prims.nat) (n2: Prims.nat) (x: t{n2 << n2})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (any_result: t).
;     Pulse.Lib.Swap.Spec.iter_fun f n1 (Pulse.Lib.Swap.Spec.iter_fun f n2 x) == any_result ==>
;     n1 + n2 >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iter_fun_add’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Swap.Spec.fst(556,0-566,39); use=Pulse.Lib.Swap.Spec.fst(556,0-566,39)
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
       (HasType @x0 (Tm_type uu___630))
       (HasType @x1 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x0 uu___630))
       (HasType @x2 Prims.nat)
       (HasType @x3 Prims.nat)
       (HasType @x4 @x0)
       (HasType @x5 (Tm_type uu___630))
       (HasType @x6 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x5 uu___630))
       (HasType @x7 Prims.nat)
       (HasType @x8 Prims.nat)
       (HasType @x9 (Tm_refine_e9a72f9e11861aab02eb5719f0e0e4d8 uu___630 @x8 @x3 @x5))
       (HasType @x10 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(562,11-562,70)
      (forall ((@x11 Term))
       (! (implies
         (and
          (HasType @x11 @x5)
          ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(562,11-562,70)
          (=
           (Pulse.Lib.Swap.Spec.iter_fun
            uu___630
            @x5
            @x6
            @x7
            (Pulse.Lib.Swap.Spec.iter_fun uu___630 @x5 @x6 @x8 @x9))
           @x11))
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(562,58-562,67)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(562,58-562,67)
          (>= (BoxInt_proj_0 (Prims.op_Addition @x7 @x8)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.iter_fun_add, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___196 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (t: Type) (f: (_: t -> Prims.GTot t)) (n: Prims.nat) (x: t).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (any_result: t). f (Pulse.Lib.Swap.Spec.iter_fun f n x) == any_result ==> n + 1 >= 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           f (Pulse.Lib.Swap.Spec.iter_fun f n x) == Pulse.Lib.Swap.Spec.iter_fun f (n + 1) x ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Swap.Spec.iter_fun f 1 (Pulse.Lib.Swap.Spec.iter_fun f n x) ==
;           Pulse.Lib.Swap.Spec.iter_fun f (1 + n) x ==>
;           p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let iter_succ_l’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___196))
       (HasType @x1 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x0 uu___196))
       (HasType @x2 Prims.nat)
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Swap.Spec.fst(576,2-576,22); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 @x0)
              ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
              (= (ApplyTT @x1 (Pulse.Lib.Swap.Spec.iter_fun uu___196 @x0 @x1 @x2 @x3)) @x5))
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(574,36-574,43)
             (or
              label_1
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
              (>= (BoxInt_proj_0 (Prims.op_Addition @x2 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(574,2-574,46); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
               (or
                label_3
                ;; def=Pulse.Lib.Swap.Spec.fst(574,2-574,46); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
                (=
                 (ApplyTT @x1 (Pulse.Lib.Swap.Spec.iter_fun uu___196 @x0 @x1 @x2 @x3))
                 (Pulse.Lib.Swap.Spec.iter_fun
                  uu___196
                  @x0
                  @x1
                  (Prims.op_Addition @x2 (BoxInt 1))
                  @x3))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
                (ApplyTT @x4 @x5)))
             :qid @query.4)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=Pulse.Lib.Swap.Spec.fst(562,11-562,70); use=Pulse.Lib.Swap.Spec.fst(576,2-576,14)
              (=
               (Pulse.Lib.Swap.Spec.iter_fun
                uu___196
                @x0
                @x1
                (BoxInt 1)
                (Pulse.Lib.Swap.Spec.iter_fun uu___196 @x0 @x1 @x2 @x3))
               (Pulse.Lib.Swap.Spec.iter_fun uu___196 @x0 @x1 (Prims.op_Addition (BoxInt 1) @x2) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(576,2-576,22)
              (ApplyTT @x4 @x5)))
            :qid @query.5)))
         :qid @query.3))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.iter_succ_l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.Swap.Spec.iter_succ_l
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_succ_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u0))
      (HasType @x3 Prims.nat)
      (HasType @x4 @x1))
     ;; def=Pulse.Lib.Swap.Spec.fst(574,2-574,46); use=Pulse.Lib.Swap.Spec.fst(574,2-574,46)
     (=
      (ApplyTT @x2 (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x4))
      (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
       ZFuel
       @u0
       @x1
       @x2
       (Prims.op_Addition @x3 (BoxInt 1))
       @x4)))
    :pattern
     ((ApplyTT @x2 (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.Swap.Spec.iter_succ_l))
  :named lemma_Pulse.Lib.Swap.Spec.iter_succ_l))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(585,12-587,3); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b))
  :named refinement_kinding_Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(585,12-587,3); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Spec.fst(585,12-587,3); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
      (=
       @x2
       (Prims.op_Subtraction (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3) (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b))
  :named refinement_interpretation_Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b))
; haseq for Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(585,12-587,3); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b @x0 @x1))))
    :qid haseqTm_refine_f1cc39a9e6ffeaff38507f63a4fc463b))
  :named haseqTm_refine_f1cc39a9e6ffeaff38507f63a4fc463b))


; Encoding query formula : forall (n: Prims.pos)
;   (l: Prims.nat)
;   (b: Pulse.Lib.Swap.Spec.bezout n l)
;   (x: Pulse.Lib.Swap.Spec.nat_up_to n)
;   (j: Pulse.Lib.Swap.Spec.nat_up_to b.q_n).
;   (forall (_: Prims.squash (j == b.q_n - 1)).
;       (* - Could not prove post-condition *)
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: Type0).
;               Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==> n > 0 ==> n >= 0))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       j == b.q_n - 1 /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Swap.Spec.jump n
;             l
;             (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) j x) ==
;           x ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) b.q_n x == x ==> p pure_result
;       ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let jump_jump_iter_pred_q’
(push) ;; push{0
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
       (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
       (HasType
        @x4
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Swap.Spec.fst(592,2-592,21); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (Tm_refine_f1cc39a9e6ffeaff38507f63a4fc463b @x4 @x2))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(582,16-582,17)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.pos)
               ;; def=Pulse.Lib.Swap.Spec.fst(189,15-579,4); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
               (= @x0 @x6))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (Tm_type U_zero))
                  ;; def=Prims.fst(160,31-160,32); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
                  (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x7)
                  ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(589,29-589,30)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Swap.Spec.fst(585,12-587,3); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
           (=
            @x4
            (Prims.op_Subtraction (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2) (BoxInt 1)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_3 (HasType @x6 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(588,11-590,3); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
               (or
                label_4
                ;; def=Pulse.Lib.Swap.Spec.fst(588,11-590,3); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
                (=
                 (Pulse.Lib.Swap.Spec.jump
                  @x0
                  @x1
                  (Pulse.Lib.Swap.Spec.iter_fun
                   U_zero
                   (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                   (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                   @x4
                   @x3))
                 @x3)))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
                (ApplyTT @x5 @x6)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.unit)
              ;; def=Pulse.Lib.Swap.Spec.fst(550,11-552,3); use=Pulse.Lib.Swap.Spec.fst(592,2-592,13)
              (=
               (Pulse.Lib.Swap.Spec.iter_fun
                U_zero
                (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
                @x3)
               @x3))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
              (ApplyTT @x5 @x6)))
            :qid @query.6)))
         :qid @query.4))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_jump_iter_pred_q, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (l: Prims.nat).
;   (n > 0 ==> n >= 0) /\
;   (forall (b: Pulse.Lib.Swap.Spec.bezout n l).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let jump_jump_iter_pred_q’
(push) ;; push{0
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.nat))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(581,13-581,14)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(582,16-582,17)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(592,2-592,21)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_jump_iter_pred_q, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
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
(declare-fun uu___235 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (s0: FStar.Seq.Base.seq t) (n: Prims.nat) (l: Prims.nat) (s: FStar.Seq.Base.seq t).
;   (* - Could not prove post-condition *)
;   n == FStar.Seq.Base.length s0 /\ 0 <= l /\ l <= n ==>
;   l <= n && n <= FStar.Seq.Base.length s0 /\
;   (forall (any_result: Prims.nat).
;       n == any_result ==>
;       (forall (any_result: FStar.Seq.Base.seq t).
;           FStar.Seq.Base.slice s0 l n == any_result ==> 0 <= l && l <= FStar.Seq.Base.length s0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let array_swap_post’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___235))
       (HasType @x1 (FStar.Seq.Base.seq uu___235 @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 Prims.nat)
       (HasType @x4 (FStar.Seq.Base.seq uu___235 @x0))
       ;; def=Pulse.Lib.Swap.Spec.fst(602,4-602,22); use=Pulse.Lib.Swap.Spec.fst(602,4-602,22)
       (= @x2 (FStar.Seq.Base.length uu___235 @x0 @x1))
       ;; def=Pulse.Lib.Swap.Spec.fst(603,4-603,10); use=Pulse.Lib.Swap.Spec.fst(603,4-603,10)
       (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
       ;; def=Pulse.Lib.Swap.Spec.fst(604,4-604,10); use=Pulse.Lib.Swap.Spec.fst(604,4-604,10)
       (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(602,4-605,66)
      (and
       ;; def=Pulse.Lib.Swap.Spec.fst(597,3-597,4); use=Pulse.Lib.Swap.Spec.fst(605,34-605,35)
       (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x2)))
       ;; def=Pulse.Lib.Swap.Spec.fst(597,3-597,4); use=Pulse.Lib.Swap.Spec.fst(605,34-605,35)
       (or
        label_2
        (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x2 (FStar.Seq.Base.length uu___235 @x0 @x1))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(602,4-605,66)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.nat)
           ;; def=FStar.Seq.Base.fsti(64,43-64,44); use=Pulse.Lib.Swap.Spec.fst(602,4-605,66)
           (= @x2 @x5))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(602,4-605,66)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (FStar.Seq.Base.seq uu___235 @x0))
              ;; def=Pulse.Lib.Swap.Spec.fst(602,4-605,66); use=Pulse.Lib.Swap.Spec.fst(602,4-605,66)
              (= (FStar.Seq.Base.slice uu___235 @x0 @x1 @x3 @x2) @x6))
             ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Swap.Spec.fst(605,64-605,65)
             (and
              ;; def=Pulse.Lib.Swap.Spec.fst(598,3-598,4); use=Pulse.Lib.Swap.Spec.fst(605,64-605,65)
              (or label_3 (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x3)))
              ;; def=Pulse.Lib.Swap.Spec.fst(598,3-598,4); use=Pulse.Lib.Swap.Spec.fst(605,64-605,65)
              (or
               label_4
               (BoxBool_proj_0
                (Prims.op_LessThanOrEqual @x3 (FStar.Seq.Base.length uu___235 @x0 @x1))))))
            :qid @query.2)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Spec.array_swap_post, 1)
; STATUS: unsat
