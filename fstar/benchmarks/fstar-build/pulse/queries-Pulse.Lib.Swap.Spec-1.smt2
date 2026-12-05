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
(declare-fun Prims.l_True () Term)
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
; _: int -> int
(declare-fun Tm_arrow_35447810753695c4fe25c93af1251992 () Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_763fc226cd7e5ac41e323fb686f29adf (Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
; n : Prims.pos (Prims.pos)
(declare-fun x_f26957a7e62b271a8736230b1e9c83c1_0 () Term)
; binder_x_f26957a7e62b271a8736230b1e9c83c1_0
;;; Fact-ids: 
(assert
 (! (HasType x_f26957a7e62b271a8736230b1e9c83c1_0 Prims.pos)
  :named binder_x_f26957a7e62b271a8736230b1e9c83c1_0))
; l : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_1 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_1
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_1 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_1))
(declare-fun Tm_refine_dd3de2055c72db7f8ff635ff63438000 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_dd3de2055c72db7f8ff635ff63438000 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_dd3de2055c72db7f8ff635ff63438000))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(109,3-167,5); use=Pulse.Lib.Swap.Spec.fst(109,3-167,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_dd3de2055c72db7f8ff635ff63438000)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
      ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_bb4e1c9af0265270f8e7a5f250f730e2_1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_dd3de2055c72db7f8ff635ff63438000))
    :qid refinement_interpretation_Tm_refine_dd3de2055c72db7f8ff635ff63438000))
  :named refinement_interpretation_Tm_refine_dd3de2055c72db7f8ff635ff63438000))
; haseq for Tm_refine_dd3de2055c72db7f8ff635ff63438000
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_dd3de2055c72db7f8ff635ff63438000))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_dd3de2055c72db7f8ff635ff63438000))
(declare-fun Pulse.Lib.Swap.Spec.mk_bezout (Term Term) Term)

(declare-fun Tm_refine_af3797429a736c08061ada639f6d2db9 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(110,7-110,19); use=Pulse.Lib.Swap.Spec.fst(110,7-110,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af3797429a736c08061ada639f6d2db9))
  :named refinement_kinding_Tm_refine_af3797429a736c08061ada639f6d2db9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(110,7-110,19); use=Pulse.Lib.Swap.Spec.fst(110,7-110,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af3797429a736c08061ada639f6d2db9 @x2 @x3))
     (HasTypeFuel @u0 @x1 (Pulse.Lib.Swap.Spec.bezout @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af3797429a736c08061ada639f6d2db9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_af3797429a736c08061ada639f6d2db9))
  :named refinement_interpretation_Tm_refine_af3797429a736c08061ada639f6d2db9))
; haseq for Tm_refine_af3797429a736c08061ada639f6d2db9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(110,7-110,19); use=Pulse.Lib.Swap.Spec.fst(110,7-110,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Pulse.Lib.Swap.Spec.bezout @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1))))
    :qid haseqTm_refine_af3797429a736c08061ada639f6d2db9))
  :named haseqTm_refine_af3797429a736c08061ada639f6d2db9))
; n: pos -> l: nat{l << l} -> Pure (bezout n l)
(declare-fun Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd () Term)
; kinding_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd (Tm_type U_zero))
  :named kinding_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(108,6-167,5); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd))
; interpretation_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(108,6-167,5); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(108,6-167,5); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(111,12-111,19)
          (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
          (HasType @x1 Prims.pos)
          (HasType @x2 Tm_refine_dd3de2055c72db7f8ff635ff63438000))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_af3797429a736c08061ada639f6d2db9 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Swap.Spec.fst(108,6-167,5); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.pos) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd))
(declare-fun Pulse.Lib.Swap.Spec.mk_bezout@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.mk_bezout@tok @x0) @x1)
     (Pulse.Lib.Swap.Spec.mk_bezout @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.mk_bezout@tok @x0) @x1))
    :qid token_correspondence_Pulse.Lib.Swap.Spec.mk_bezout))
  :named token_correspondence_Pulse.Lib.Swap.Spec.mk_bezout))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.Swap.Spec.mk_bezout@tok Tm_arrow_b431ccc0dc23672f159336c92e4a7bfd))
     ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.mk_bezout@tok @x1) @x2)
        (Pulse.Lib.Swap.Spec.mk_bezout @x1 @x2))
       :pattern ((Pulse.Lib.Swap.Spec.mk_bezout @x1 @x2))
       :qid function_token_typing_Pulse.Lib.Swap.Spec.mk_bezout.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Swap.Spec.mk_bezout@tok))
    :qid function_token_typing_Pulse.Lib.Swap.Spec.mk_bezout))
  :named function_token_typing_Pulse.Lib.Swap.Spec.mk_bezout))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(107,8-107,17); use=Pulse.Lib.Swap.Spec.fst(107,8-107,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(111,12-111,19)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x0))
      (HasType @x0 Prims.pos)
      (HasType @x1 Tm_refine_dd3de2055c72db7f8ff635ff63438000))
     (HasType
      (Pulse.Lib.Swap.Spec.mk_bezout @x0 @x1)
      (Tm_refine_af3797429a736c08061ada639f6d2db9 @x0 @x1)))
    :pattern ((Pulse.Lib.Swap.Spec.mk_bezout @x0 @x1))
    :qid typing_Pulse.Lib.Swap.Spec.mk_bezout))
  :named typing_Pulse.Lib.Swap.Spec.mk_bezout))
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
; Encoding query formula : (n > 0 ==> n >= 0) /\
; (forall (any_result: Prims.pos).
;     n == any_result ==>
;     (forall (any_result: Type0). Pulse.Lib.Swap.Spec.bezout n l == any_result ==> n > 0 ==> n >= 0)) /\
; (forall (p: Prims.pure_post (Pulse.Lib.Swap.Spec.bezout n l)).
;     l < n /\ (forall (pure_result: Pulse.Lib.Swap.Spec.bezout n l). p pure_result) ==>
;     (forall (k: Prims.pure_post (Pulse.Lib.Swap.Spec.bezout n l)).
;         (forall (x: Pulse.Lib.Swap.Spec.bezout n l). {:pattern Prims.guard_free (k x)}
;             (x ==
;               (match l = 0 with
;                 | true -> Pulse.Lib.Swap.Spec.Mkbezout_t n 1 0 1 0
;                 | _ ->
;                   Pulse.Lib.Swap.Spec.Mkbezout_t (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).d
;                     ((Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).q_n * (n / l) +
;                       (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).q_l)
;                     (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).q_n
;                     (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).u_l
;                     ((Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).u_n +
;                       -
;                       n / l * (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).u_l)) ==>
;               (forall (return_val: Pulse.Lib.Swap.Spec.bezout n l). return_val == x ==> p return_val
;               )) ==>
;             k x) ==>
;         (l = 0 == true ==>
;           (forall (pure_result: Prims.unit).
;               n == n * 1 ==>
;               (forall (pure_result: Prims.unit).
;                   0 == n * 0 ==>
;                   (forall (pure_result: Prims.unit).
;                       n == n * 1 + 0 * (Pulse.Lib.Swap.Spec.Mkbezout_t n 1 0 1 0).u_l ==>
;                       Pulse.Lib.Swap.Spec.bezout_prop n l (Pulse.Lib.Swap.Spec.Mkbezout_t n 1 0 1 0) /\
;                       (forall (any_result: Pulse.Lib.Swap.Spec.bezout_t). k any_result))))) /\
;         (~(l = 0 = true) ==>
;           (forall (b: Prims.bool).
;               l = 0 == b ==>
;               (l >= 0 ==> l <> 0) /\
;               (forall (any_result: Prims.nat).
;                   l == any_result ==>
;                   (forall (any_result: Prims.int).
;                       n % l == any_result ==>
;                       (l >= 0 ==> l <> 0) /\
;                       (forall (any_result: Prims.nat).
;                           l == any_result ==>
;                           (forall (any_result: Prims.int).
;                               n / l == any_result ==>
;                               (l >= 0 ==> l <> 0) /\
;                               (forall (any_result: Prims.nat).
;                                   l == any_result ==>
;                                   (forall (pure_result: Prims.unit).
;                                       n = n / l * l + n % l ==>
;                                       any_result >= 0 /\
;                                       (l >= 0 ==> l > 0) /\
;                                       (forall (any_result: Prims.nat).
;                                           l == any_result ==>
;                                           any_result >= 0 /\ any_result << l /\
;                                           (forall (any_result: Prims.int).
;                                               any_result == any_result ==>
;                                               any_result < l /\
;                                               (forall (pure_result:
;                                                   Pulse.Lib.Swap.Spec.bezout l any_result).
;                                                   Pulse.Lib.Swap.Spec.mk_bezout l any_result ==
;                                                   pure_result ==>
;                                                   (forall (any_result: Prims.pos).
;                                                       pure_result.d == any_result ==>
;                                                       (forall (any_result: Prims.nat).
;                                                           pure_result.q_n == any_result ==>
;                                                           (forall (any_result: Prims.nat).
;                                                               pure_result.q_l == any_result ==>
;                                                               (forall (any_result: Prims.int).
;                                                                   pure_result.u_n == any_result ==>
;                                                                   (forall (any_result: Prims.int).
;                                                                       pure_result.u_l == any_result ==>
;                                                                       (forall (b: Prims.int).
;                                                                           l * any_result +
;                                                                           any_result ==
;                                                                           b ==>
;                                                                           n == b /\
;                                                                           (forall (pure_result:
;                                                                               Prims.unit).
;                                                                               n == b ==>
;                                                                               any_result *
;                                                                               any_result *
;                                                                               any_result +
;                                                                               any_result *
;                                                                               any_result ==
;                                                                               n /\
;                                                                               (forall (pure_result:
;                                                                                   Prims.unit).
;                                                                                   any_result *
;                                                                                   any_result *
;                                                                                   any_result +
;                                                                                   any_result *
;                                                                                   any_result ==
;                                                                                   n ==>
;                                                                                   (forall (pure_result:
;                                                                                       Prims.unit).
;                                                                                       any_result *
;                                                                                       any_result *
;                                                                                       any_result +
;                                                                                       any_result *
;                                                                                       any_result ==
;                                                                                       any_result *
;                                                                                       (any_result *
;                                                                                         any_result +
;                                                                                         any_result) ==>
;                                                                                       n +
;                                                                                       -
;                                                                                       l * any_result ==
;                                                                                       any_result /\
;                                                                                       (forall (pure_result:
;                                                                                           Prims.unit)
;                                                                                         .
;                                                                                           n +
;                                                                                           -
;                                                                                           l *
;                                                                                           any_result ==
;                                                                                           any_result ==>
;                                                                                           l *
;                                                                                           pure_result
;                                                                                             .u_n +
;                                                                                           (n +
;                                                                                             -
;                                                                                             l *
;                                                                                             any_result
;                                                                                           ) *
;                                                                                           pure_result
;                                                                                             .u_l ==
;                                                                                           any_result /\
;                                                                                           (forall (pure_result:
;                                                                                               Prims.unit)
;                                                                                             .
;                                                                                               l *
;                                                                                               pure_result
;                                                                                                 .u_n +
;                                                                                               (n +
;                                                                                                 -
;                                                                                                 l *
;                                                                                                 any_result
;                                                                                               ) *
;                                                                                               pure_result
;                                                                                                 .u_l ==
;                                                                                               any_result ==>
;                                                                                               (forall
;                                                                                                   (pure_result:
;                                                                                                   Prims.unit)
;                                                                                                 .
;                                                                                                   n *
;                                                                                                   pure_result
;                                                                                                     .u_l +
;                                                                                                   l *
;                                                                                                   (pure_result
;                                                                                                       .u_n +
;                                                                                                     -
;                                                                                                     any_result *
;                                                                                                     pure_result
;                                                                                                       .u_l
;                                                                                                   ) ==
;                                                                                                   l *
;                                                                                                   pure_result
;                                                                                                     .u_n +
;                                                                                                   (n +
;                                                                                                     -
;                                                                                                     l *
;                                                                                                     any_result
;                                                                                                   ) *
;                                                                                                   pure_result
;                                                                                                     .u_l ==>
;                                                                                                   any_result *
;                                                                                                   any_result +
;                                                                                                   any_result >=
;                                                                                                   0 /\
;                                                                                                   (forall
;                                                                                                       (any_result:
;                                                                                                       Prims.int)
;                                                                                                     .
;                                                                                                       any_result *
;                                                                                                       any_result +
;                                                                                                       any_result ==
;                                                                                                       any_result ==>
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (any_result:
;                                                                                                           Pulse.Lib.Swap.Spec.bezout_t)
;                                                                                                         .
;                                                                                                           Pulse.Lib.Swap.Spec.Mkbezout_t
;                                                                                                             any_result
;                                                                                                             (
;                                                                                                               any_result *
;                                                                                                               any_result +
;                                                                                                               any_result
;                                                                                                             )
;                                                                                                             any_result
;                                                                                                             pure_result
;                                                                                                               .u_l
;                                                                                                             (
;                                                                                                               pure_result
;                                                                                                                 .u_n +
;                                                                                                               -
;                                                                                                               any_result *
;                                                                                                               pure_result
;                                                                                                                 .u_l
;                                                                                                             ) ==
;                                                                                                           any_result ==>
;                                                                                                           Pulse.Lib.Swap.Spec.bezout_prop
;                                                                                                             n
;                                                                                                             l
;                                                                                                             any_result
;                                                                                                            /\
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (any_result:
;                                                                                                               Pulse.Lib.Swap.Spec.bezout_t)
;                                                                                                             .
;                                                                                                               k
;                                                                                                                 any_result
; 
;                                                                                                           )
;                                                                                                       )
;                                                                                                   ))
;                                                                                           ))))))))))
;                                                   )))))))))))))) /\
; (forall (p: Prims.pure_post (Pulse.Lib.Swap.Spec.bezout n l)).
;     l < n /\ (forall (pure_result: Pulse.Lib.Swap.Spec.bezout n l). p pure_result) ==>
;     l < n /\
;     (forall (pure_result: Pulse.Lib.Swap.Spec.bezout n l).
;         pure_result ==
;         (match l = 0 with
;           | true -> Pulse.Lib.Swap.Spec.Mkbezout_t n 1 0 1 0
;           | _ ->
;             Pulse.Lib.Swap.Spec.Mkbezout_t (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).d
;               ((Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).q_n * (n / l) +
;                 (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).q_l)
;               (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).q_n
;               (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).u_l
;               ((Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).u_n +
;                 -
;                 n / l * (Pulse.Lib.Swap.Spec.mk_bezout l (n % l)).u_l)) ==>
;         (forall (return_val: Pulse.Lib.Swap.Spec.bezout n l).
;             return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mk_bezout’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
   (and
    (implies
     ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
     (> (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0) (BoxInt_proj_0 (BoxInt 0)))
     ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(108,3-108,4)
     (or
      label_1
      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
      (>= (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0) (BoxInt_proj_0 (BoxInt 0)))))
    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Pulse.Lib.Swap.Spec.fst(101,3-108,4); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
        (= x_f26957a7e62b271a8736230b1e9c83c1_0 @x0))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_type U_zero))
           ;; def=Prims.fst(407,13-407,14); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
           (=
            (Pulse.Lib.Swap.Spec.bezout
             x_f26957a7e62b271a8736230b1e9c83c1_0
             x_bb4e1c9af0265270f8e7a5f250f730e2_1)
            @x1)
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
           (> (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(108,3-108,4)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
           (>= (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0) (BoxInt_proj_0 (BoxInt 0)))))
         :qid @query.1)))
      :qid @query))
    ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post
          U_zero
          (Pulse.Lib.Swap.Spec.bezout
           x_f26957a7e62b271a8736230b1e9c83c1_0
           x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
        (<
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
         (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
        (forall ((@x1 Term))
         (! (implies
           (or
            label_3
            (HasType
             @x1
             (Pulse.Lib.Swap.Spec.bezout
              x_f26957a7e62b271a8736230b1e9c83c1_0
              x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
             (ApplyTT @x0 @x1)))
          :qid @query.3)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType
            @x1
            (Prims.pure_post
             U_zero
             (Pulse.Lib.Swap.Spec.bezout
              x_f26957a7e62b271a8736230b1e9c83c1_0
              x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
           (forall ((@x2 Term))
            (! (implies
              (implies
               ;; def=Pulse.Lib.Swap.Spec.fst(110,7-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
               (=
                @x2
                (let
                  ((@lb3
                    (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0))))
                 (ite
                  (= @lb3 (BoxBool true))
                  (Pulse.Lib.Swap.Spec.Mkbezout_t
                   x_f26957a7e62b271a8736230b1e9c83c1_0
                   (BoxInt 1)
                   (BoxInt 0)
                   (BoxInt 1)
                   (BoxInt 0))
                  (Pulse.Lib.Swap.Spec.Mkbezout_t
                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                    (Pulse.Lib.Swap.Spec.mk_bezout
                     x_bb4e1c9af0265270f8e7a5f250f730e2_1
                     (Prims.op_Modulus
                      x_f26957a7e62b271a8736230b1e9c83c1_0
                      x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                   (Prims.op_Addition
                    (Prims.op_Star
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                      (Pulse.Lib.Swap.Spec.mk_bezout
                       x_bb4e1c9af0265270f8e7a5f250f730e2_1
                       (Prims.op_Modulus
                        x_f26957a7e62b271a8736230b1e9c83c1_0
                        x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                     (Prims.op_Division
                      x_f26957a7e62b271a8736230b1e9c83c1_0
                      x_bb4e1c9af0265270f8e7a5f250f730e2_1))
                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                     (Pulse.Lib.Swap.Spec.mk_bezout
                      x_bb4e1c9af0265270f8e7a5f250f730e2_1
                      (Prims.op_Modulus
                       x_f26957a7e62b271a8736230b1e9c83c1_0
                       x_bb4e1c9af0265270f8e7a5f250f730e2_1))))
                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                    (Pulse.Lib.Swap.Spec.mk_bezout
                     x_bb4e1c9af0265270f8e7a5f250f730e2_1
                     (Prims.op_Modulus
                      x_f26957a7e62b271a8736230b1e9c83c1_0
                      x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                    (Pulse.Lib.Swap.Spec.mk_bezout
                     x_bb4e1c9af0265270f8e7a5f250f730e2_1
                     (Prims.op_Modulus
                      x_f26957a7e62b271a8736230b1e9c83c1_0
                      x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                   (Prims.op_Addition
                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                     (Pulse.Lib.Swap.Spec.mk_bezout
                      x_bb4e1c9af0265270f8e7a5f250f730e2_1
                      (Prims.op_Modulus
                       x_f26957a7e62b271a8736230b1e9c83c1_0
                       x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                    (Prims.op_Minus
                     (Prims.op_Star
                      (Prims.op_Division
                       x_f26957a7e62b271a8736230b1e9c83c1_0
                       x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                       (Pulse.Lib.Swap.Spec.mk_bezout
                        x_bb4e1c9af0265270f8e7a5f250f730e2_1
                        (Prims.op_Modulus
                         x_f26957a7e62b271a8736230b1e9c83c1_0
                         x_bb4e1c9af0265270f8e7a5f250f730e2_1))))))))))
               ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType
                    @x3
                    (Pulse.Lib.Swap.Spec.bezout
                     x_f26957a7e62b271a8736230b1e9c83c1_0
                     x_bb4e1c9af0265270f8e7a5f250f730e2_1))
                   ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                   (= @x3 @x2))
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (Valid
                   ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                   (ApplyTT @x0 @x3)))
                 :qid @query.6)))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.5)))
          ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
          (and
           (implies
            ;; def=Pulse.Lib.Swap.Spec.fst(114,5-114,10); use=Pulse.Lib.Swap.Spec.fst(114,5-114,10)
            (=
             (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0))
             (BoxBool true))
            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(129,4-129,10)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.unit)
                ;; def=Pulse.Lib.Swap.Spec.fst(129,11-129,33); use=Pulse.Lib.Swap.Spec.fst(129,4-129,10)
                (=
                 x_f26957a7e62b271a8736230b1e9c83c1_0
                 (Prims.op_Star x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(130,4-130,10)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.unit)
                   ;; def=Pulse.Lib.Swap.Spec.fst(130,11-130,33); use=Pulse.Lib.Swap.Spec.fst(130,4-130,10)
                   (= (BoxInt 0) (Prims.op_Star x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 0))))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(131,4-131,10)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.unit)
                      ;; def=Pulse.Lib.Swap.Spec.fst(131,11-131,45); use=Pulse.Lib.Swap.Spec.fst(131,4-131,10)
                      (=
                       x_f26957a7e62b271a8736230b1e9c83c1_0
                       (Prims.op_Addition
                        (Prims.op_Star x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
                        (Prims.op_Star
                         (BoxInt 0)
                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                          (Pulse.Lib.Swap.Spec.Mkbezout_t
                           x_f26957a7e62b271a8736230b1e9c83c1_0
                           (BoxInt 1)
                           (BoxInt 0)
                           (BoxInt 1)
                           (BoxInt 0)))))))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                     (and
                      ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(132,4-132,7)
                      (or
                       label_4
                       ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(132,4-132,7)
                       (Valid
                        ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(132,4-132,7)
                        (Pulse.Lib.Swap.Spec.bezout_prop
                         x_f26957a7e62b271a8736230b1e9c83c1_0
                         x_bb4e1c9af0265270f8e7a5f250f730e2_1
                         (Pulse.Lib.Swap.Spec.Mkbezout_t
                          x_f26957a7e62b271a8736230b1e9c83c1_0
                          (BoxInt 1)
                          (BoxInt 0)
                          (BoxInt 1)
                          (BoxInt 0)))))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                      (forall ((@x5 Term))
                       (! (implies
                         (HasType @x5 Pulse.Lib.Swap.Spec.bezout_t)
                         ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                         (Valid
                          ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                          (ApplyTT @x1 @x5)))
                        :qid @query.10))))
                    :qid @query.9)))
                 :qid @query.8)))
              :qid @query.7)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
            (not
             ;; def=Pulse.Lib.Swap.Spec.fst(114,5-114,10); use=Pulse.Lib.Swap.Spec.fst(114,5-114,10)
             (=
              (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0))
              (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.bool)
                ;; def=Pulse.Lib.Swap.Spec.fst(114,5-166,7); use=Pulse.Lib.Swap.Spec.fst(114,5-166,7)
                (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0)) @x2))
               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
               (and
                (implies
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(135,19-135,20)
                 (>= (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(135,19-135,20)
                 (or
                  label_5
                  ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(135,19-135,20)
                  (not (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0)))))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.nat)
                    ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                    (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 @x3))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.int)
                       ;; def=Pulse.Lib.Swap.Spec.fst(135,8-135,20); use=Pulse.Lib.Swap.Spec.fst(135,8-135,20)
                       (=
                        (Prims.op_Modulus
                         x_f26957a7e62b271a8736230b1e9c83c1_0
                         x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                        @x4))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                      (and
                       (implies
                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(136,17-136,18)
                        (>=
                         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                         (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(136,17-136,18)
                        (or
                         label_6
                         ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(136,17-136,18)
                         (not (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0)))))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.nat)
                           ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                           (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 @x5))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.int)
                              ;; def=Pulse.Lib.Swap.Spec.fst(136,8-136,18); use=Pulse.Lib.Swap.Spec.fst(136,8-136,18)
                              (=
                               (Prims.op_Division
                                x_f26957a7e62b271a8736230b1e9c83c1_0
                                x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                               @x6))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                             (and
                              (implies
                               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(137,36-137,37)
                               (>=
                                (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                                (BoxInt_proj_0 (BoxInt 0)))
                               ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(137,36-137,37)
                               (or
                                label_7
                                ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(137,36-137,37)
                                (not (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0)))))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 Prims.nat)
                                  ;; def=FStar.Math.Lemmas.fsti(265,44-265,45); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                  (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 @x7))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(137,4-137,33)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     ;; def=FStar.Math.Lemmas.fsti(266,8-266,33); use=Pulse.Lib.Swap.Spec.fst(137,4-137,33)
                                     (=
                                      x_f26957a7e62b271a8736230b1e9c83c1_0
                                      (Prims.op_Addition
                                       (Prims.op_Star
                                        (Prims.op_Division
                                         x_f26957a7e62b271a8736230b1e9c83c1_0
                                         x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                                       (Prims.op_Modulus
                                        x_f26957a7e62b271a8736230b1e9c83c1_0
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_1))))
                                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                    (and
                                     ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(138,27-138,31)
                                     (or
                                      label_8
                                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(138,27-138,31)
                                      (>= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (BoxInt 0))))
                                     (implies
                                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(138,25-138,26)
                                      (>=
                                       (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                                       (BoxInt_proj_0 (BoxInt 0)))
                                      ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(138,25-138,26)
                                      (or
                                       label_9
                                       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(138,25-138,26)
                                       (>
                                        (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                                        (BoxInt_proj_0 (BoxInt 0)))))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType @x9 Prims.nat)
                                         ;; def=Pulse.Lib.Swap.Spec.fst(108,3-109,4); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                         (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 @x9))
                                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                        (and
                                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(138,27-138,31)
                                         (or
                                          label_10
                                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(138,27-138,31)
                                          (>= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (BoxInt 0))))
                                         ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(138,27-138,31)
                                         (or
                                          label_11
                                          ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(138,27-138,31)
                                          (Valid
                                           ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(138,27-138,31)
                                           (Prims.precedes
                                            U_zero
                                            U_zero
                                            Prims.nat
                                            Prims.nat
                                            @x4
                                            x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 Prims.int)
                                             ;; def=Pulse.Lib.Swap.Spec.fst(109,3-135,12); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                             (= @x4 @x10))
                                            ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(138,15-138,24)
                                            (and
                                             ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(138,15-138,24)
                                             (or
                                              label_12
                                              ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(138,15-138,24)
                                              (<
                                               (BoxInt_proj_0 @x4)
                                               (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(138,15-138,24)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x11
                                                  (Pulse.Lib.Swap.Spec.bezout
                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                   @x4))
                                                 ;; def=Pulse.Lib.Swap.Spec.fst(138,8-138,31); use=Pulse.Lib.Swap.Spec.fst(138,8-138,31)
                                                 (=
                                                  (Pulse.Lib.Swap.Spec.mk_bezout
                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                   @x4)
                                                  @x11))
                                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                (forall ((@x12 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x12 Prims.pos)
                                                    ;; def=Pulse.Lib.Swap.Spec.fst(139,8-139,18); use=Pulse.Lib.Swap.Spec.fst(139,8-139,18)
                                                    (=
                                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                      @x11)
                                                     @x12))
                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                   (forall ((@x13 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x13 Prims.nat)
                                                       ;; def=Pulse.Lib.Swap.Spec.fst(140,8-140,22); use=Pulse.Lib.Swap.Spec.fst(140,8-140,22)
                                                       (=
                                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                         @x11)
                                                        @x13))
                                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                      (forall ((@x14 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x14 Prims.nat)
                                                          ;; def=Pulse.Lib.Swap.Spec.fst(141,8-141,28); use=Pulse.Lib.Swap.Spec.fst(141,8-141,28)
                                                          (=
                                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                            @x11)
                                                           @x14))
                                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                         (forall ((@x15 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x15 Prims.int)
                                                             ;; def=Pulse.Lib.Swap.Spec.fst(142,15-142,32); use=Pulse.Lib.Swap.Spec.fst(142,15-142,32)
                                                             (=
                                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                               @x11)
                                                              @x15))
                                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                            (forall ((@x16 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x16 Prims.int)
                                                                ;; def=Pulse.Lib.Swap.Spec.fst(143,15-143,35); use=Pulse.Lib.Swap.Spec.fst(143,15-143,35)
                                                                (=
                                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                  @x11)
                                                                 @x16))
                                                               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                               (forall ((@x17 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x17 Prims.int)
                                                                   ;; def=Pulse.Lib.Swap.Spec.fst(144,8-144,30); use=Pulse.Lib.Swap.Spec.fst(144,8-144,30)
                                                                   (=
                                                                    (Prims.op_Addition
                                                                     (Prims.op_Star
                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                      @x6)
                                                                     @x4)
                                                                    @x17))
                                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(145,4-145,10)
                                                                  (and
                                                                   ;; def=Pulse.Lib.Swap.Spec.fst(145,11-145,24); use=Pulse.Lib.Swap.Spec.fst(145,4-145,10)
                                                                   (or
                                                                    label_13
                                                                    ;; def=Pulse.Lib.Swap.Spec.fst(145,11-145,24); use=Pulse.Lib.Swap.Spec.fst(145,4-145,10)
                                                                    (=
                                                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                     @x17))
                                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(145,4-145,10)
                                                                   (forall ((@x18 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x18 Prims.unit)
                                                                       ;; def=Pulse.Lib.Swap.Spec.fst(145,11-145,24); use=Pulse.Lib.Swap.Spec.fst(145,4-145,10)
                                                                       (=
                                                                        x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                        @x17))
                                                                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(149,4-149,10)
                                                                      (and
                                                                       ;; def=Pulse.Lib.Swap.Spec.fst(149,11-149,24); use=Pulse.Lib.Swap.Spec.fst(149,4-149,10)
                                                                       (or
                                                                        label_14
                                                                        ;; def=Pulse.Lib.Swap.Spec.fst(149,11-149,24); use=Pulse.Lib.Swap.Spec.fst(149,4-149,10)
                                                                        (=
                                                                         (Prims.op_Addition
                                                                          (Prims.op_Star
                                                                           (Prims.op_Star @x12 @x13)
                                                                           @x6)
                                                                          (Prims.op_Star @x12 @x14))
                                                                         x_f26957a7e62b271a8736230b1e9c83c1_0))
                                                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(149,4-149,10)
                                                                       (forall ((@x19 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x19 Prims.unit)
                                                                           ;; def=Pulse.Lib.Swap.Spec.fst(149,11-149,24); use=Pulse.Lib.Swap.Spec.fst(149,4-149,10)
                                                                           (=
                                                                            (Prims.op_Addition
                                                                             (Prims.op_Star
                                                                              (Prims.op_Star
                                                                               @x12
                                                                               @x13)
                                                                              @x6)
                                                                             (Prims.op_Star
                                                                              @x12
                                                                              @x14))
                                                                            x_f26957a7e62b271a8736230b1e9c83c1_0))
                                                                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(151,4-151,10)
                                                                          (forall ((@x20 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x20
                                                                               Prims.unit)
                                                                              ;; def=Pulse.Lib.Swap.Spec.fst(151,11-151,38); use=Pulse.Lib.Swap.Spec.fst(151,4-151,10)
                                                                              (=
                                                                               (Prims.op_Addition
                                                                                (Prims.op_Star
                                                                                 (Prims.op_Star
                                                                                  @x12
                                                                                  @x13)
                                                                                 @x6)
                                                                                (Prims.op_Star
                                                                                 @x12
                                                                                 @x14))
                                                                               (Prims.op_Star
                                                                                @x12
                                                                                (Prims.op_Addition
                                                                                 (Prims.op_Star
                                                                                  @x13
                                                                                  @x6)
                                                                                 @x14))))
                                                                             ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(153,4-153,10)
                                                                             (and
                                                                              ;; def=Pulse.Lib.Swap.Spec.fst(153,11-153,30); use=Pulse.Lib.Swap.Spec.fst(153,4-153,10)
                                                                              (or
                                                                               label_15
                                                                               ;; def=Pulse.Lib.Swap.Spec.fst(153,11-153,30); use=Pulse.Lib.Swap.Spec.fst(153,4-153,10)
                                                                               (=
                                                                                (Prims.op_Addition
                                                                                 x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                                 (Prims.op_Minus
                                                                                  (Prims.op_Star
                                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                   @x6)))
                                                                                @x4))
                                                                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(153,4-153,10)
                                                                              (forall ((@x21 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x21
                                                                                   Prims.unit)
                                                                                  ;; def=Pulse.Lib.Swap.Spec.fst(153,11-153,30); use=Pulse.Lib.Swap.Spec.fst(153,4-153,10)
                                                                                  (=
                                                                                   (Prims.op_Addition
                                                                                    x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                                    (Prims.op_Minus
                                                                                     (Prims.op_Star
                                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                      @x6)))
                                                                                   @x4))
                                                                                 ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(155,4-155,10)
                                                                                 (and
                                                                                  ;; def=Pulse.Lib.Swap.Spec.fst(155,11-155,23); use=Pulse.Lib.Swap.Spec.fst(155,4-155,10)
                                                                                  (or
                                                                                   label_16
                                                                                   ;; def=Pulse.Lib.Swap.Spec.fst(155,11-155,23); use=Pulse.Lib.Swap.Spec.fst(155,4-155,10)
                                                                                   (=
                                                                                    (Prims.op_Addition
                                                                                     (Prims.op_Star
                                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                       @x11))
                                                                                     (Prims.op_Star
                                                                                      (Prims.op_Addition
                                                                                       x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                                       (Prims.op_Minus
                                                                                        (Prims.op_Star
                                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                         @x6)))
                                                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                       @x11)))
                                                                                    @x12))
                                                                                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(155,4-155,10)
                                                                                  (forall
                                                                                    ((@x22 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x22
                                                                                       Prims.unit)
                                                                                      ;; def=Pulse.Lib.Swap.Spec.fst(155,11-155,23); use=Pulse.Lib.Swap.Spec.fst(155,4-155,10)
                                                                                      (=
                                                                                       (Prims.op_Addition
                                                                                        (Prims.op_Star
                                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                          @x11))
                                                                                        (Prims.op_Star
                                                                                         (Prims.op_Addition
                                                                                          x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                                          (Prims.op_Minus
                                                                                           (Prims.op_Star
                                                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                            @x6)))
                                                                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                          @x11)))
                                                                                       @x12))
                                                                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(157,4-157,10)
                                                                                     (forall
                                                                                       ((@x23 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x23
                                                                                          Prims.unit)
                                                                                         ;; def=Pulse.Lib.Swap.Spec.fst(157,11-157,53); use=Pulse.Lib.Swap.Spec.fst(157,4-157,10)
                                                                                         (=
                                                                                          (Prims.op_Addition
                                                                                           (Prims.op_Star
                                                                                            x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                             @x11))
                                                                                           (Prims.op_Star
                                                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                            (Prims.op_Addition
                                                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                              @x11)
                                                                                             (Prims.op_Minus
                                                                                              (Prims.op_Star
                                                                                               @x6
                                                                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                                @x11))))))
                                                                                          (Prims.op_Addition
                                                                                           (Prims.op_Star
                                                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                             @x11))
                                                                                           (Prims.op_Star
                                                                                            (Prims.op_Addition
                                                                                             x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                                             (Prims.op_Minus
                                                                                              (Prims.op_Star
                                                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                               @x6)))
                                                                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                             @x11)))))
                                                                                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                                                        (and
                                                                                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(160,12-160,15)
                                                                                         (or
                                                                                          label_17
                                                                                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(160,12-160,15)
                                                                                          (>=
                                                                                           (BoxInt_proj_0
                                                                                            (Prims.op_Addition
                                                                                             (Prims.op_Star
                                                                                              @x13
                                                                                              @x6)
                                                                                             @x14))
                                                                                           (BoxInt_proj_0
                                                                                            (BoxInt
                                                                                             0))))
                                                                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                                                         (forall
                                                                                           ((@x24
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x24
                                                                                              Prims.int)
                                                                                             ;; def=Pulse.Lib.Swap.Spec.fst(74,2-150,18); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                                                             (=
                                                                                              (Prims.op_Addition
                                                                                               (Prims.op_Star
                                                                                                @x13
                                                                                                @x6)
                                                                                               @x14)
                                                                                              @x24))
                                                                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                                                            (forall
                                                                                              ((@x25
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x25
                                                                                                 Pulse.Lib.Swap.Spec.bezout_t)
                                                                                                ;; def=Pulse.Lib.Swap.Spec.fst(158,8-163,16); use=Pulse.Lib.Swap.Spec.fst(158,8-163,16)
                                                                                                (=
                                                                                                 (Pulse.Lib.Swap.Spec.Mkbezout_t
                                                                                                  @x12
                                                                                                  (Prims.op_Addition
                                                                                                   (Prims.op_Star
                                                                                                    @x13
                                                                                                    @x6)
                                                                                                   @x14)
                                                                                                  @x13
                                                                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                                   @x11)
                                                                                                  (Prims.op_Addition
                                                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                                    @x11)
                                                                                                   (Prims.op_Minus
                                                                                                    (Prims.op_Star
                                                                                                     @x6
                                                                                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                                      @x11)))))
                                                                                                 @x25))
                                                                                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                                                               (and
                                                                                                ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(166,4-166,7)
                                                                                                (or
                                                                                                 label_18
                                                                                                 ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(166,4-166,7)
                                                                                                 (Valid
                                                                                                  ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(166,4-166,7)
                                                                                                  (Pulse.Lib.Swap.Spec.bezout_prop
                                                                                                   x_f26957a7e62b271a8736230b1e9c83c1_0
                                                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                                                                                   @x25)))
                                                                                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                                                                (forall
                                                                                                  ((@x26
                                                                                                    Term))
                                                                                                 (! (implies
                                                                                                   (HasType
                                                                                                    @x26
                                                                                                    Pulse.Lib.Swap.Spec.bezout_t)
                                                                                                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                                                                   (Valid
                                                                                                    ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
                                                                                                    (ApplyTT
                                                                                                     @x1
                                                                                                     @x26)))
                                                                                                  :qid
                                                                                                   @query.35))))
                                                                                              :qid
                                                                                               @query.34)))
                                                                                           :qid
                                                                                            @query.33))))
                                                                                       :qid
                                                                                        @query.32)))
                                                                                    :qid @query.31))))
                                                                                :qid @query.30))))
                                                                            :qid @query.29)))
                                                                         :qid @query.28))))
                                                                     :qid @query.27))))
                                                                 :qid @query.26)))
                                                              :qid @query.25)))
                                                           :qid @query.24)))
                                                        :qid @query.23)))
                                                     :qid @query.22)))
                                                  :qid @query.21)))
                                               :qid @query.20))))
                                           :qid @query.19))))
                                       :qid @query.18))))
                                   :qid @query.17)))
                                :qid @query.16))))
                            :qid @query.15)))
                         :qid @query.14))))
                     :qid @query.13)))
                  :qid @query.12))))
              :qid @query.11)))))
         :qid @query.4)))
      :qid @query.2))
    ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post
          U_zero
          (Pulse.Lib.Swap.Spec.bezout
           x_f26957a7e62b271a8736230b1e9c83c1_0
           x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
        (<
         (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
         (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
        (forall ((@x1 Term))
         (! (implies
           (or
            label_19
            (HasType
             @x1
             (Pulse.Lib.Swap.Spec.bezout
              x_f26957a7e62b271a8736230b1e9c83c1_0
              x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
             (ApplyTT @x0 @x1)))
          :qid @query.37)))
       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
       (and
        ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
        (or
         label_20
         ;; def=Pulse.Lib.Swap.Spec.fst(111,12-111,19); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
         (<
          (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_1)
          (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0)))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType
             @x1
             (Pulse.Lib.Swap.Spec.bezout
              x_f26957a7e62b271a8736230b1e9c83c1_0
              x_bb4e1c9af0265270f8e7a5f250f730e2_1))
            ;; def=Pulse.Lib.Swap.Spec.fst(110,7-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
            (=
             @x1
             (let
               ((@lb2 (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0))))
              (ite
               (= @lb2 (BoxBool true))
               (Pulse.Lib.Swap.Spec.Mkbezout_t
                x_f26957a7e62b271a8736230b1e9c83c1_0
                (BoxInt 1)
                (BoxInt 0)
                (BoxInt 1)
                (BoxInt 0))
               (Pulse.Lib.Swap.Spec.Mkbezout_t
                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                 (Pulse.Lib.Swap.Spec.mk_bezout
                  x_bb4e1c9af0265270f8e7a5f250f730e2_1
                  (Prims.op_Modulus
                   x_f26957a7e62b271a8736230b1e9c83c1_0
                   x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                (Prims.op_Addition
                 (Prims.op_Star
                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                   (Pulse.Lib.Swap.Spec.mk_bezout
                    x_bb4e1c9af0265270f8e7a5f250f730e2_1
                    (Prims.op_Modulus
                     x_f26957a7e62b271a8736230b1e9c83c1_0
                     x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                  (Prims.op_Division
                   x_f26957a7e62b271a8736230b1e9c83c1_0
                   x_bb4e1c9af0265270f8e7a5f250f730e2_1))
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                  (Pulse.Lib.Swap.Spec.mk_bezout
                   x_bb4e1c9af0265270f8e7a5f250f730e2_1
                   (Prims.op_Modulus
                    x_f26957a7e62b271a8736230b1e9c83c1_0
                    x_bb4e1c9af0265270f8e7a5f250f730e2_1))))
                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                 (Pulse.Lib.Swap.Spec.mk_bezout
                  x_bb4e1c9af0265270f8e7a5f250f730e2_1
                  (Prims.op_Modulus
                   x_f26957a7e62b271a8736230b1e9c83c1_0
                   x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                 (Pulse.Lib.Swap.Spec.mk_bezout
                  x_bb4e1c9af0265270f8e7a5f250f730e2_1
                  (Prims.op_Modulus
                   x_f26957a7e62b271a8736230b1e9c83c1_0
                   x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                (Prims.op_Addition
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                  (Pulse.Lib.Swap.Spec.mk_bezout
                   x_bb4e1c9af0265270f8e7a5f250f730e2_1
                   (Prims.op_Modulus
                    x_f26957a7e62b271a8736230b1e9c83c1_0
                    x_bb4e1c9af0265270f8e7a5f250f730e2_1)))
                 (Prims.op_Minus
                  (Prims.op_Star
                   (Prims.op_Division
                    x_f26957a7e62b271a8736230b1e9c83c1_0
                    x_bb4e1c9af0265270f8e7a5f250f730e2_1)
                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                    (Pulse.Lib.Swap.Spec.mk_bezout
                     x_bb4e1c9af0265270f8e7a5f250f730e2_1
                     (Prims.op_Modulus
                      x_f26957a7e62b271a8736230b1e9c83c1_0
                      x_bb4e1c9af0265270f8e7a5f250f730e2_1)))))))))))
           ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (Pulse.Lib.Swap.Spec.bezout
                 x_f26957a7e62b271a8736230b1e9c83c1_0
                 x_bb4e1c9af0265270f8e7a5f250f730e2_1))
               ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
               (= @x2 @x1))
              ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
              (Valid
               ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
               (ApplyTT @x0 @x2)))
             :qid @query.39)))
          :qid @query.38))))
      :qid @query.36))))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.mk_bezout, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_46bbeed1d2d18069ee6c5056d582b072 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(109,3-167,5); use=Pulse.Lib.Swap.Spec.fst(109,3-167,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_46bbeed1d2d18069ee6c5056d582b072 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_46bbeed1d2d18069ee6c5056d582b072 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_46bbeed1d2d18069ee6c5056d582b072))
  :named refinement_kinding_Tm_refine_46bbeed1d2d18069ee6c5056d582b072))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(109,3-167,5); use=Pulse.Lib.Swap.Spec.fst(109,3-167,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_46bbeed1d2d18069ee6c5056d582b072 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
      ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(114,2-167,5); use=Pulse.Lib.Swap.Spec.fst(114,2-167,5)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_46bbeed1d2d18069ee6c5056d582b072 @x2)))
    :qid refinement_interpretation_Tm_refine_46bbeed1d2d18069ee6c5056d582b072))
  :named refinement_interpretation_Tm_refine_46bbeed1d2d18069ee6c5056d582b072))
; haseq for Tm_refine_46bbeed1d2d18069ee6c5056d582b072
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(109,3-167,5); use=Pulse.Lib.Swap.Spec.fst(109,3-167,5)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_46bbeed1d2d18069ee6c5056d582b072 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_46bbeed1d2d18069ee6c5056d582b072 @x0))))
    :qid haseqTm_refine_46bbeed1d2d18069ee6c5056d582b072))
  :named haseqTm_refine_46bbeed1d2d18069ee6c5056d582b072))
; Encoding query formula : forall (n: Prims.pos) (l: Prims.nat) (n: Prims.pos) (l: Prims.nat{l << l}).
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Type0). Pulse.Lib.Swap.Spec.bezout n l == any_result ==> n > 0 ==> n >= 0
;       ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mk_bezout’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Swap.Spec.fst(107,0-167,5); use=Pulse.Lib.Swap.Spec.fst(107,0-167,5)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.pos)
       (HasType @x3 (Tm_refine_46bbeed1d2d18069ee6c5056d582b072 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(110,15-110,16)
        (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(110,15-110,16)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(110,15-110,16)
         (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.pos)
           ;; def=Pulse.Lib.Swap.Spec.fst(101,3-108,4); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
           (= @x2 @x4))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_type U_zero))
              ;; def=Prims.fst(407,13-407,14); use=Pulse.Lib.Swap.Spec.fst(108,6-167,5)
              (= (Pulse.Lib.Swap.Spec.bezout @x2 @x3) @x5)
              ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(112,21-112,25)
              (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(110,15-110,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(112,21-112,25)
              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Spec.mk_bezout, 2)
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.nat) (l: Prims.nat) (bz: Pulse.Lib.Swap.Spec.bezout n l).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (any_result: Prims.int).
;         bz.q_n == any_result ==>
;         (forall (any_result: Prims.pos). bz.d == any_result ==> bz.d > 0 ==> bz.d <> 0)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). bz.q_n == n / bz.d ==> p pure_result) ==>
;       (forall (any_result: Prims.int).
;           bz.q_n == any_result ==>
;           (forall (any_result: Prims.pos).
;               bz.d == any_result ==>
;               (bz.d > 0 ==> bz.d <> 0) /\
;               (forall (return_val: Prims.nonzero).
;                   return_val == bz.d ==>
;                   bz.d == return_val ==>
;                   (forall (pure_result: Prims.unit).
;                       bz.q_n * bz.d / bz.d == bz.q_n ==> p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bezout_q_eq’
(push) ;; push{0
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
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Swap.Spec.fst(176,2-176,28); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
              (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2) @x4))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.pos)
                 ;; def=Prims.fst(665,24-665,31); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                 (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) @x5)
                 ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                 (>
                  (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))
                  (BoxInt_proj_0 (BoxInt 0))))
                ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(174,17-174,21)
                (or
                 label_1
                 ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                 (not (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) (BoxInt 0)))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(174,2-174,22); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
               (or
                label_3
                ;; def=Pulse.Lib.Swap.Spec.fst(174,2-174,22); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                (=
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
                 (Prims.op_Division @x0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                (ApplyTT @x3 @x4)))
             :qid @query.5)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.Math.Lemmas.fsti(209,20-209,21); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
              (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2) @x4))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.pos)
                 ;; def=FStar.Math.Lemmas.fsti(209,30-209,37); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                 (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) @x5))
                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(176,24-176,28)
                  (>
                   (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))
                   (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(176,24-176,28)
                  (or
                   label_4
                   ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(176,24-176,28)
                   (not (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) (BoxInt 0)))))
                 ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.nonzero)
                     ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                     (= @x6 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))
                     ;; def=FStar.Math.Lemmas.fsti(209,28-209,29); use=Pulse.Lib.Swap.Spec.fst(176,2-176,28)
                     (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) @x6))
                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(176,2-176,16)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.unit)
                        ;; def=FStar.Math.Lemmas.fsti(209,47-209,65); use=Pulse.Lib.Swap.Spec.fst(176,2-176,16)
                        (=
                         (Prims.op_Division
                          (Prims.op_Star
                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))
                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))
                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(176,2-176,16)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(176,2-176,16)
                        (ApplyTT @x3 @x7)))
                      :qid @query.9)))
                   :qid @query.8))))
               :qid @query.7)))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.bezout_q_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___197 () Universe)
; t : Type (Type)
(declare-fun x_335e35d90ed9dd3de7f1d72ca1e1634c_1 () Term)
; binder_x_335e35d90ed9dd3de7f1d72ca1e1634c_1
;;; Fact-ids: 
(assert
 (! (HasType x_335e35d90ed9dd3de7f1d72ca1e1634c_1 (Tm_type uu___197))
  :named binder_x_335e35d90ed9dd3de7f1d72ca1e1634c_1))
; f : _: t -> Prims.GTot t (_: t -> Prims.GTot t)
(declare-fun x_9a687ac93ff9ee5a9ef0603298ab633e_2 () Term)
; _: t -> Prims.GTot t
(declare-fun Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd (Universe) Term)
; kinding_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd @u0) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd))
  :named kinding_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd @u2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd))
; interpretation_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd @u1))
     ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 x_335e35d90ed9dd3de7f1d72ca1e1634c_1)
        (HasType (ApplyTT @x0 @x2) x_335e35d90ed9dd3de7f1d72ca1e1634c_1))
       :pattern ((ApplyTT @x0 @x2))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd @u1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd))
; binder_x_9a687ac93ff9ee5a9ef0603298ab633e_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_9a687ac93ff9ee5a9ef0603298ab633e_2
   (Tm_ghost_arrow_8edf97bf28dcaef61639ab9027389abd uu___197))
  :named binder_x_9a687ac93ff9ee5a9ef0603298ab633e_2))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_3 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_3 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3))
; x : t (t)
(declare-fun x_b10223141ff2e3b3666d288ddfcff1a5_4 () Term)
; binder_x_b10223141ff2e3b3666d288ddfcff1a5_4
;;; Fact-ids: 
(assert
 (! (HasType x_b10223141ff2e3b3666d288ddfcff1a5_4 x_335e35d90ed9dd3de7f1d72ca1e1634c_1)
  :named binder_x_b10223141ff2e3b3666d288ddfcff1a5_4))
; _: t -> Prims.GTot t
(declare-fun Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 (Term Universe) Term)
; kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
  :named kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x2 @u3)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
; interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061
;;; Fact-ids: 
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
(declare-fun Tm_refine_530af13a92908dec03c98da6fcc5c603 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(182,3-187,31); use=Pulse.Lib.Swap.Spec.fst(182,3-187,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_530af13a92908dec03c98da6fcc5c603 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_530af13a92908dec03c98da6fcc5c603 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_530af13a92908dec03c98da6fcc5c603))
  :named refinement_kinding_Tm_refine_530af13a92908dec03c98da6fcc5c603))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(182,3-187,31); use=Pulse.Lib.Swap.Spec.fst(182,3-187,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_530af13a92908dec03c98da6fcc5c603 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Pulse.Lib.Swap.Spec.fst(185,2-187,31); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
      ;; def=Pulse.Lib.Swap.Spec.fst(185,2-187,31); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(185,2-187,31); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 x_bb4e1c9af0265270f8e7a5f250f730e2_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_530af13a92908dec03c98da6fcc5c603 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_530af13a92908dec03c98da6fcc5c603))
  :named refinement_interpretation_Tm_refine_530af13a92908dec03c98da6fcc5c603))
; haseq for Tm_refine_530af13a92908dec03c98da6fcc5c603
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(182,3-187,31); use=Pulse.Lib.Swap.Spec.fst(182,3-187,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_530af13a92908dec03c98da6fcc5c603 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_530af13a92908dec03c98da6fcc5c603 @u0 @x1 @x2))))
    :qid haseqTm_refine_530af13a92908dec03c98da6fcc5c603))
  :named haseqTm_refine_530af13a92908dec03c98da6fcc5c603))
(declare-fun Pulse.Lib.Swap.Spec.iter_fun (Universe Term Term Term Term) Term)


; f: (_: t -> Prims.GTot t) -> n: nat -> x: t{n << n} -> GTot t
(declare-fun Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd (Universe) Term)
; kinding_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-187,31); use=Pulse.Lib.Swap.Spec.fst(179,7-187,31)
  (forall ((@u0 Universe))
   (! (HasType (Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd @u0) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd))
  :named kinding_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-187,31); use=Pulse.Lib.Swap.Spec.fst(179,7-187,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd @u2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd))
; interpretation_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-187,31); use=Pulse.Lib.Swap.Spec.fst(179,7-187,31)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd @u1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(179,4-187,31); use=Pulse.Lib.Swap.Spec.fst(179,7-187,31)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x2 @u1))
          (HasType @x4 Prims.nat)
          (HasType @x5 (Tm_refine_530af13a92908dec03c98da6fcc5c603 @u1 @x4 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x2))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Swap.Spec.fst(179,4-187,31); use=Pulse.Lib.Swap.Spec.fst(179,7-187,31)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd.2))
      ;; def=Pulse.Lib.Swap.Spec.fst(179,4-187,31); use=Pulse.Lib.Swap.Spec.fst(179,7-187,31)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd.3))))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd @u1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd))
(declare-fun Pulse.Lib.Swap.Spec.iter_fun@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Swap.Spec.iter_fun@tok @u0) @x1) @x2) @x3) @x4)
       (Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Swap.Spec.iter_fun@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.Swap.Spec.iter_fun.1))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun@tok @u0))
    :qid token_correspondence_Pulse.Lib.Swap.Spec.iter_fun))
  :named token_correspondence_Pulse.Lib.Swap.Spec.iter_fun))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Swap.Spec.iter_fun@tok @u0)
     (Tm_ghost_arrow_692b3a101d7d3aadc656df3764e980bd @u0))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun@tok @u0))
    :qid function_token_typing_Pulse.Lib.Swap.Spec.iter_fun))
  :named function_token_typing_Pulse.Lib.Swap.Spec.iter_fun))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u0))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_530af13a92908dec03c98da6fcc5c603 @u0 @x3 @x1)))
     (HasType (Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Swap.Spec.iter_fun))
  :named typing_Pulse.Lib.Swap.Spec.iter_fun))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post t).
;   (forall (x: t). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(n = 0 = true) ==>
;   (forall (b: Prims.bool).
;       n = 0 == b ==>
;       n - 1 >= 0 /\
;       (forall (return_val: Prims.nat).
;           return_val == n - 1 ==> (forall (any_result: t). f x == any_result ==> n - 1 << n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iter_fun’
(push) ;; push{0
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
      (and
       (HasType @x0 (Prims.pure_post uu___197 x_335e35d90ed9dd3de7f1d72ca1e1634c_1))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1))
       ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
       (not
        ;; def=Pulse.Lib.Swap.Spec.fst(185,5-185,10); use=Pulse.Lib.Swap.Spec.fst(185,5-185,10)
        (=
         (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 0))
         (BoxBool true))))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.bool)
          ;; def=Pulse.Lib.Swap.Spec.fst(185,5-187,31); use=Pulse.Lib.Swap.Spec.fst(185,5-187,31)
          (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 0)) @x1))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
         (and
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(187,18-187,25)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(187,18-187,25)
           (>=
            (BoxInt_proj_0 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 1)))
            (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
              (= @x2 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 1))))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 x_335e35d90ed9dd3de7f1d72ca1e1634c_1)
                 ;; def=Pulse.Lib.Swap.Spec.fst(182,3-187,31); use=Pulse.Lib.Swap.Spec.fst(185,2-187,31)
                 (=
                  (ApplyTT x_9a687ac93ff9ee5a9ef0603298ab633e_2 x_b10223141ff2e3b3666d288ddfcff1a5_4)
                  @x3))
                ;; def=Pulse.Lib.Swap.Spec.fst(185,2-187,31); use=Pulse.Lib.Swap.Spec.fst(187,26-187,31)
                (or
                 label_2
                 ;; def=Pulse.Lib.Swap.Spec.fst(185,2-187,31); use=Pulse.Lib.Swap.Spec.fst(187,26-187,31)
                 (Valid
                  ;; def=Pulse.Lib.Swap.Spec.fst(185,2-187,31); use=Pulse.Lib.Swap.Spec.fst(187,26-187,31)
                  (Prims.precedes
                   U_zero
                   U_zero
                   Prims.nat
                   Prims.nat
                   (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 1))
                   x_bb4e1c9af0265270f8e7a5f250f730e2_3))))
               :qid @query.4)))
            :qid @query.3))))
        :qid @query.2)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.iter_fun, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Swap.Spec.nat_up_to (Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; Equation for Pulse.Lib.Swap.Spec.nat_up_to
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.nat_up_to; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(189,4-189,13); use=Pulse.Lib.Swap.Spec.fst(189,4-189,13)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
    :pattern ((Pulse.Lib.Swap.Spec.nat_up_to @x0))
    :qid equation_Pulse.Lib.Swap.Spec.nat_up_to))
  :named equation_Pulse.Lib.Swap.Spec.nat_up_to))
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (l: Prims.nat) (x: Pulse.Lib.Swap.Spec.nat_up_to n).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n <> 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Prims.int).
;           (x + l) % n == any_result ==> (x + l) % n >= 0 /\ (x + l) % n < n))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let jump’
(push) ;; push{0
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
       (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(195,18-196,13)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(195,18-195,19)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(196,12-196,13)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(196,12-196,13)
        (or
         label_2
         ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(196,12-196,13)
         (not (= @x0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=Pulse.Lib.Swap.Spec.fst(196,2-196,13); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
           (= @x0 @x3))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=Pulse.Lib.Swap.Spec.fst(195,7-196,13); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
              (= (Prims.op_Modulus (Prims.op_Addition @x2 @x1) @x0) @x4))
             ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
             (and
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
               (>=
                (BoxInt_proj_0 (Prims.op_Modulus (Prims.op_Addition @x2 @x1) @x0))
                (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
              (or
               label_4
               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
               (<
                (BoxInt_proj_0 (Prims.op_Modulus (Prims.op_Addition @x2 @x1) @x0))
                (BoxInt_proj_0 @x0)))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (l: Prims.nat).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let jump’
(push) ;; push{0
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.nat)
       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(194,16-194,17)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(196,2-196,13)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump, 2)
; STATUS: unsat
