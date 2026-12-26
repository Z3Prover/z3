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
; Encoding query formula : forall (n: Prims.pos)
;   (l: Prims.pos)
;   (b: Pulse.Lib.Swap.Spec.bezout n l)
;   (kl: Prims.int)
;   (kn: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.int).
;     kl * l == kn * n /\
;     (forall (ghost_result: Prims.int). kl == ghost_result * b.q_n ==> p ghost_result) ==>
;     (forall (pure_result: Prims.unit).
;         b.d * b.q_n * b.u_n + b.d * b.q_l * b.u_l == b.d * (b.u_n * b.q_n + b.u_l * b.q_l) ==>
;         (forall (pure_result: Prims.unit).
;             b.d == b.d * 1 ==>
;             b.d * (b.u_n * b.q_n + b.u_l * b.q_l) == b.d * 1 /\
;             (forall (pure_result: Prims.unit).
;                 b.d * (b.u_n * b.q_n + b.u_l * b.q_l) == b.d * 1 ==>
;                 (forall (any_result: Prims.int).
;                     b.d == any_result ==>
;                     (forall (any_result: Prims.int).
;                         b.u_n * b.q_n + b.u_l * b.q_l == any_result ==>
;                         b.d * (b.u_n * b.q_n + b.u_l * b.q_l) == b.d * 1 /\ b.d <> 0 /\
;                         (forall (pure_result: Prims.unit).
;                             b.u_n * b.q_n + b.u_l * b.q_l == 1 ==>
;                             b.u_n * b.q_n + b.u_l * b.q_l == 1 /\
;                             (forall (pure_result: Prims.unit).
;                                 b.u_n * b.q_n + b.u_l * b.q_l == 1 ==>
;                                 (forall (any_result: Prims.bool).
;                                     b.u_l = 0 == any_result ==>
;                                     (forall (k: Prims.pure_post Prims.int).
;                                         (forall (x: Prims.int). {:pattern Prims.guard_free (k x)}
;                                             (x ==
;                                               (match b.u_l = 0 with
;                                                 | true -> kl
;                                                 | _ -> kn * b.u_l + kl * b.u_n) ==>
;                                               (forall (return_val: Prims.int).
;                                                   return_val == x ==> p return_val)) ==>
;                                             k x) ==>
;                                         (b.u_l = 0 == true ==>
;                                           (forall (any_result: Prims.int).
;                                               b.u_n == any_result ==>
;                                               (forall (any_result: Prims.nat).
;                                                   b.q_n == any_result ==>
;                                                   (forall (any_result: Prims.int).
;                                                       b.u_l == any_result ==>
;                                                       (forall (any_result: Prims.int).
;                                                           b.q_l == any_result ==>
;                                                           b.u_n * b.q_n + b.u_l * b.q_l == 1 /\
;                                                           b.u_l == 0 /\
;                                                           (forall (pure_result: Prims.unit).
;                                                               b.u_n == 1 /\ b.q_n == 1 ==>
;                                                               b.q_n == 1 /\
;                                                               (forall (pure_result: Prims.unit).
;                                                                   b.q_n == 1 ==>
;                                                                   (forall (pure_result: Prims.unit).
;                                                                       kl * 1 == kl ==>
;                                                                       (forall (any_result:
;                                                                           Prims.int).
;                                                                           k any_result))))))))) /\
;                                         (~(b.u_l = 0 = true) ==>
;                                           (forall (b: Prims.bool).
;                                               b.u_l = 0 == b ==>
;                                               kl * (b.d * b.q_l) == kn * (b.d * b.q_n) /\
;                                               (forall (pure_result: Prims.unit).
;                                                   kl * (b.d * b.q_l) == kn * (b.d * b.q_n) ==>
;                                                   (forall (pure_result: Prims.unit).
;                                                       kl * (b.d * b.q_l) == b.d * (kl * b.q_l) ==>
;                                                       (forall (pure_result: Prims.unit).
;                                                           kn * (b.d * b.q_n) == b.d * (kn * b.q_n) ==>
;                                                           b.d * (kl * b.q_l) == b.d * (kn * b.q_n) /\
;                                                           (forall (pure_result: Prims.unit).
;                                                               b.d * (kl * b.q_l) ==
;                                                               b.d * (kn * b.q_n) ==>
;                                                               (forall (any_result: Prims.int).
;                                                                   b.d == any_result ==>
;                                                                   (forall (any_result: Prims.int).
;                                                                       kl * b.q_l == any_result ==>
;                                                                       (forall (any_result:
;                                                                           Prims.int).
;                                                                           kn * b.q_n == any_result ==>
;                                                                           b.d * (kl * b.q_l) ==
;                                                                           b.d * (kn * b.q_n) /\
;                                                                           b.d <> 0 /\
;                                                                           (forall (pure_result:
;                                                                               Prims.unit).
;                                                                               kl * b.q_l ==
;                                                                               kn * b.q_n ==>
;                                                                               kl * b.q_l ==
;                                                                               kn * b.q_n /\
;                                                                               (forall (pure_result:
;                                                                                   Prims.unit).
;                                                                                   kl * b.q_l ==
;                                                                                   kn * b.q_n ==>
;                                                                                   b.u_l *
;                                                                                   (kl * b.q_l) ==
;                                                                                   b.u_l *
;                                                                                   (kn * b.q_n) /\
;                                                                                   (forall (pure_result:
;                                                                                       Prims.unit).
;                                                                                       b.u_l *
;                                                                                       (kl * b.q_l) ==
;                                                                                       b.u_l *
;                                                                                       (kn * b.q_n) ==>
;                                                                                       (forall (pure_result:
;                                                                                           Prims.unit)
;                                                                                         .
;                                                                                           b.u_l *
;                                                                                           (kl *
;                                                                                           b.q_l) ==
;                                                                                           kl *
;                                                                                           (b.u_l *
;                                                                                           b.q_l) ==>
;                                                                                           (forall (pure_result:
;                                                                                               Prims.unit)
;                                                                                             .
;                                                                                               b.u_l *
;                                                                                               (kn *
;                                                                                               b.q_n) ==
;                                                                                               kn *
;                                                                                               b.u_l *
;                                                                                               b.q_n ==>
;                                                                                               kl *
;                                                                                               (b.u_l *
;                                                                                               b.q_l) ==
;                                                                                               kn *
;                                                                                               b.u_l *
;                                                                                               b.q_n /\
;                                                                                               (forall
;                                                                                                   (pure_result:
;                                                                                                   Prims.unit)
;                                                                                                 .
;                                                                                                   kl *
;                                                                                                   (b
;                                                                                                     .u_l *
;                                                                                                   b
;                                                                                                     .q_l) ==
;                                                                                                   kn *
;                                                                                                   b
;                                                                                                     .u_l *
;                                                                                                   b
;                                                                                                     .q_n ==>
;                                                                                                   (forall
;                                                                                                       (pure_result:
;                                                                                                       Prims.unit)
;                                                                                                     .
;                                                                                                       kl *
;                                                                                                       (
;                                                                                                         1 +
;                                                                                                         -
;                                                                                                         b
;                                                                                                           .u_n *
;                                                                                                         b
;                                                                                                           .q_n
;                                                                                                       ) ==
;                                                                                                       kl +
;                                                                                                       -
;                                                                                                       kl *
;                                                                                                       b
;                                                                                                         .u_n *
;                                                                                                       b
;                                                                                                         .q_n ==>
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (pure_result:
;                                                                                                           Prims.unit)
;                                                                                                         .
;                                                                                                           kl *
;                                                                                                           b
;                                                                                                             .u_n *
;                                                                                                           b
;                                                                                                             .q_n +
;                                                                                                           kn *
;                                                                                                           b
;                                                                                                             .u_l *
;                                                                                                           b
;                                                                                                             .q_n ==
;                                                                                                           (
;                                                                                                             kn *
;                                                                                                             b
;                                                                                                               .u_l +
;                                                                                                             kl *
;                                                                                                             b
;                                                                                                               .u_n
;                                                                                                           ) *
;                                                                                                           b
;                                                                                                             .q_n ==>
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (any_result:
;                                                                                                               Prims.int)
;                                                                                                             .
;                                                                                                               k
;                                                                                                                 any_result
; 
;                                                                                                           )
;                                                                                                       )
;                                                                                                   ))
;                                                                                           ))))))))))
;                                                   )))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let gauss’
(push) ;; push{0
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
       (HasType @x1 Prims.pos)
       (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
       (HasType @x3 Prims.int)
       (HasType @x4 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.int))
          ;; def=Pulse.Lib.Swap.Spec.fst(423,12-425,3); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
          (= (Prims.op_Star @x3 @x1) (Prims.op_Star @x4 @x0))
          ;; def=Prims.fst(453,36-453,100); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.int))
              ;; def=Pulse.Lib.Swap.Spec.fst(427,4-427,19); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
              (or
               label_2
               ;; def=Pulse.Lib.Swap.Spec.fst(427,4-427,19); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
               (= @x3 (Prims.op_Star @x6 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))))
             ;; def=Prims.fst(453,85-453,99); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
             (Valid
              ;; def=Prims.fst(453,85-453,99); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(453,85-453,99); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
              (Valid
               ;; def=Prims.fst(453,85-453,99); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(429,2-429,8)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=Pulse.Lib.Swap.Spec.fst(429,9-429,97); use=Pulse.Lib.Swap.Spec.fst(429,2-429,8)
             (=
              (Prims.op_Addition
               (Prims.op_Star
                (Prims.op_Star
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2))
               (Prims.op_Star
                (Prims.op_Star
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2))
                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)))
              (Prims.op_Star
               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
               (Prims.op_Addition
                (Prims.op_Star
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                (Prims.op_Star
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2))))))
            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(430,2-430,8)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.unit)
                ;; def=Pulse.Lib.Swap.Spec.fst(430,9-430,25); use=Pulse.Lib.Swap.Spec.fst(430,2-430,8)
                (=
                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
                 (Prims.op_Star (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) (BoxInt 1))))
               ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(431,2-431,8)
               (and
                ;; def=Pulse.Lib.Swap.Spec.fst(431,9-431,59); use=Pulse.Lib.Swap.Spec.fst(431,2-431,8)
                (or
                 label_3
                 ;; def=Pulse.Lib.Swap.Spec.fst(431,9-431,59); use=Pulse.Lib.Swap.Spec.fst(431,2-431,8)
                 (=
                  (Prims.op_Star
                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
                   (Prims.op_Addition
                    (Prims.op_Star
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                    (Prims.op_Star
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2))))
                  (Prims.op_Star (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) (BoxInt 1))))
                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(431,2-431,8)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 Prims.unit)
                    ;; def=Pulse.Lib.Swap.Spec.fst(431,9-431,59); use=Pulse.Lib.Swap.Spec.fst(431,2-431,8)
                    (=
                     (Prims.op_Star
                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
                      (Prims.op_Addition
                       (Prims.op_Star
                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                       (Prims.op_Star
                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2))))
                     (Prims.op_Star (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) (BoxInt 1))))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Prims.int)
                       ;; def=Pulse.Lib.Swap.Spec.fst(37,3-432,22); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                       (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) @x9))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 Prims.int)
                          ;; def=Pulse.Lib.Swap.Spec.fst(38,3-432,54); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                          (=
                           (Prims.op_Addition
                            (Prims.op_Star
                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                            (Prims.op_Star
                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2)))
                           @x10))
                         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(432,2-432,18)
                         (and
                          ;; def=Pulse.Lib.Swap.Spec.fst(41,4-41,20); use=Pulse.Lib.Swap.Spec.fst(432,2-432,18)
                          (or
                           label_4
                           ;; def=Pulse.Lib.Swap.Spec.fst(41,4-41,20); use=Pulse.Lib.Swap.Spec.fst(432,2-432,18)
                           (=
                            (Prims.op_Star
                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
                             (Prims.op_Addition
                              (Prims.op_Star
                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                              (Prims.op_Star
                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2))))
                            (Prims.op_Star
                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
                             (BoxInt 1))))
                          ;; def=Pulse.Lib.Swap.Spec.fst(42,4-42,10); use=Pulse.Lib.Swap.Spec.fst(432,2-432,18)
                          (or
                           label_5
                           ;; def=Pulse.Lib.Swap.Spec.fst(42,4-42,10); use=Pulse.Lib.Swap.Spec.fst(432,2-432,18)
                           (not (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2) (BoxInt 0))))
                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(432,2-432,18)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 Prims.unit)
                              ;; def=Pulse.Lib.Swap.Spec.fst(44,11-46,3); use=Pulse.Lib.Swap.Spec.fst(432,2-432,18)
                              (=
                               (Prims.op_Addition
                                (Prims.op_Star
                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                                (Prims.op_Star
                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2)))
                               (BoxInt 1)))
                             ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(433,2-433,8)
                             (and
                              ;; def=Pulse.Lib.Swap.Spec.fst(433,9-433,45); use=Pulse.Lib.Swap.Spec.fst(433,2-433,8)
                              (or
                               label_6
                               ;; def=Pulse.Lib.Swap.Spec.fst(433,9-433,45); use=Pulse.Lib.Swap.Spec.fst(433,2-433,8)
                               (=
                                (Prims.op_Addition
                                 (Prims.op_Star
                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                                 (Prims.op_Star
                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2)))
                                (BoxInt 1)))
                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(433,2-433,8)
                              (forall ((@x12 Term))
                               (! (implies
                                 (and
                                  (HasType @x12 Prims.unit)
                                  ;; def=Pulse.Lib.Swap.Spec.fst(433,9-433,45); use=Pulse.Lib.Swap.Spec.fst(433,2-433,8)
                                  (=
                                   (Prims.op_Addition
                                    (Prims.op_Star
                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                                    (Prims.op_Star
                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2)))
                                   (BoxInt 1)))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType @x13 Prims.bool)
                                     ;; def=Pulse.Lib.Swap.Spec.fst(434,5-434,14); use=Pulse.Lib.Swap.Spec.fst(434,5-434,14)
                                     (=
                                      (Prims.op_Equality
                                       Prims.int
                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                                       (BoxInt 0))
                                      @x13))
                                    ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                    (forall ((@x14 Term))
                                     (! (implies
                                       (and
                                        (HasType @x14 (Prims.pure_post U_zero Prims.int))
                                        ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                        (forall ((@x15 Term))
                                         (! (implies
                                           (implies
                                            ;; def=Pulse.Lib.Swap.Spec.fst(422,8-454,5); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                            (=
                                             @x15
                                             (let
                                               ((@lb16
                                                 (Prims.op_Equality
                                                  Prims.int
                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                   @x2)
                                                  (BoxInt 0))))
                                              (ite
                                               (= @lb16 (BoxBool true))
                                               @x3
                                               (Prims.op_Addition
                                                (Prims.op_Star
                                                 @x4
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                  @x2))
                                                (Prims.op_Star
                                                 @x3
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                  @x2))))))
                                            ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                            (forall ((@x16 Term))
                                             (! (implies
                                               (and
                                                (HasType @x16 Prims.int)
                                                ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                (= @x16 @x15))
                                               ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                               (Valid
                                                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                (ApplyTT @x5 @x16)))
                                              :qid @query.13)))
                                           ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                           (Valid
                                            ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                            (ApplyTT @x14 @x15)))
                                          :weight 0
                                          :pattern ((ApplyTT @x14 @x15))
                                          :qid @query.12)))
                                       ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                       (and
                                        (implies
                                         ;; def=Pulse.Lib.Swap.Spec.fst(434,5-434,14); use=Pulse.Lib.Swap.Spec.fst(434,5-434,14)
                                         (=
                                          (Prims.op_Equality
                                           Prims.int
                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                                           (BoxInt 0))
                                          (BoxBool true))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (HasType @x15 Prims.int)
                                             ;; def=Pulse.Lib.Swap.Spec.fst(50,3-436,31); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                             (=
                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
                                              @x15))
                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                            (forall ((@x16 Term))
                                             (! (implies
                                               (and
                                                (HasType @x16 Prims.nat)
                                                ;; def=Pulse.Lib.Swap.Spec.fst(51,3-436,37); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                (=
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                  @x2)
                                                 @x16))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                               (forall ((@x17 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x17 Prims.int)
                                                   ;; def=Pulse.Lib.Swap.Spec.fst(52,3-436,43); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                   (=
                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                     @x2)
                                                    @x17))
                                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                  (forall ((@x18 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x18 Prims.int)
                                                      ;; def=Pulse.Lib.Swap.Spec.fst(52,6-436,49); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                      (=
                                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                        @x2)
                                                       @x18))
                                                     ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(436,4-436,25)
                                                     (and
                                                      ;; def=Pulse.Lib.Swap.Spec.fst(55,4-55,26); use=Pulse.Lib.Swap.Spec.fst(436,4-436,25)
                                                      (or
                                                       label_7
                                                       ;; def=Pulse.Lib.Swap.Spec.fst(55,4-55,26); use=Pulse.Lib.Swap.Spec.fst(436,4-436,25)
                                                       (=
                                                        (Prims.op_Addition
                                                         (Prims.op_Star
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                           @x2)
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                           @x2))
                                                         (Prims.op_Star
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                           @x2)
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                           @x2)))
                                                        (BoxInt 1)))
                                                      ;; def=Pulse.Lib.Swap.Spec.fst(56,4-56,11); use=Pulse.Lib.Swap.Spec.fst(436,4-436,25)
                                                      (or
                                                       label_8
                                                       ;; def=Pulse.Lib.Swap.Spec.fst(56,4-56,11); use=Pulse.Lib.Swap.Spec.fst(436,4-436,25)
                                                       (=
                                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                         @x2)
                                                        (BoxInt 0)))
                                                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(436,4-436,25)
                                                      (forall ((@x19 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x19 Prims.unit)
                                                          ;; def=Pulse.Lib.Swap.Spec.fst(59,4-59,11); use=Pulse.Lib.Swap.Spec.fst(436,4-436,25)
                                                          (=
                                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                            @x2)
                                                           (BoxInt 1))
                                                          ;; def=Pulse.Lib.Swap.Spec.fst(59,15-59,22); use=Pulse.Lib.Swap.Spec.fst(436,4-436,25)
                                                          (=
                                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                            @x2)
                                                           (BoxInt 1)))
                                                         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(437,4-437,10)
                                                         (and
                                                          ;; def=Pulse.Lib.Swap.Spec.fst(437,11-437,23); use=Pulse.Lib.Swap.Spec.fst(437,4-437,10)
                                                          (or
                                                           label_9
                                                           ;; def=Pulse.Lib.Swap.Spec.fst(437,11-437,23); use=Pulse.Lib.Swap.Spec.fst(437,4-437,10)
                                                           (=
                                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                             @x2)
                                                            (BoxInt 1)))
                                                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(437,4-437,10)
                                                          (forall ((@x20 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x20 Prims.unit)
                                                              ;; def=Pulse.Lib.Swap.Spec.fst(437,11-437,23); use=Pulse.Lib.Swap.Spec.fst(437,4-437,10)
                                                              (=
                                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                @x2)
                                                               (BoxInt 1)))
                                                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(438,4-438,10)
                                                             (forall ((@x21 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x21 Prims.unit)
                                                                 ;; def=Pulse.Lib.Swap.Spec.fst(438,11-438,25); use=Pulse.Lib.Swap.Spec.fst(438,4-438,10)
                                                                 (=
                                                                  (Prims.op_Star @x3 (BoxInt 1))
                                                                  @x3))
                                                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                (forall ((@x22 Term))
                                                                 (! (implies
                                                                   (HasType @x22 Prims.int)
                                                                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                   (Valid
                                                                    ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                    (ApplyTT @x14 @x22)))
                                                                  :qid @query.21)))
                                                               :qid @query.20)))
                                                            :qid @query.19))))
                                                        :qid @query.18))))
                                                    :qid @query.17)))
                                                 :qid @query.16)))
                                              :qid @query.15)))
                                           :qid @query.14)))
                                        (implies
                                         ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                         (not
                                          ;; def=Pulse.Lib.Swap.Spec.fst(434,5-434,14); use=Pulse.Lib.Swap.Spec.fst(434,5-434,14)
                                          (=
                                           (Prims.op_Equality
                                            Prims.int
                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)
                                            (BoxInt 0))
                                           (BoxBool true)))
                                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (HasType @x15 Prims.bool)
                                             ;; def=Pulse.Lib.Swap.Spec.fst(434,5-453,27); use=Pulse.Lib.Swap.Spec.fst(434,5-453,27)
                                             (=
                                              (Prims.op_Equality
                                               Prims.int
                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                @x2)
                                               (BoxInt 0))
                                              @x15))
                                            ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(441,4-441,10)
                                            (and
                                             ;; def=Pulse.Lib.Swap.Spec.fst(441,11-441,53); use=Pulse.Lib.Swap.Spec.fst(441,4-441,10)
                                             (or
                                              label_10
                                              ;; def=Pulse.Lib.Swap.Spec.fst(441,11-441,53); use=Pulse.Lib.Swap.Spec.fst(441,4-441,10)
                                              (=
                                               (Prims.op_Star
                                                @x3
                                                (Prims.op_Star
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                  @x2)
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                  @x2)))
                                               (Prims.op_Star
                                                @x4
                                                (Prims.op_Star
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                  @x2)
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                  @x2)))))
                                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(441,4-441,10)
                                             (forall ((@x16 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x16 Prims.unit)
                                                 ;; def=Pulse.Lib.Swap.Spec.fst(441,11-441,53); use=Pulse.Lib.Swap.Spec.fst(441,4-441,10)
                                                 (=
                                                  (Prims.op_Star
                                                   @x3
                                                   (Prims.op_Star
                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                     @x2)
                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                     @x2)))
                                                  (Prims.op_Star
                                                   @x4
                                                   (Prims.op_Star
                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                     @x2)
                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                     @x2)))))
                                                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(442,4-442,10)
                                                (forall ((@x17 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x17 Prims.unit)
                                                    ;; def=Pulse.Lib.Swap.Spec.fst(442,11-442,53); use=Pulse.Lib.Swap.Spec.fst(442,4-442,10)
                                                    (=
                                                     (Prims.op_Star
                                                      @x3
                                                      (Prims.op_Star
                                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                        @x2)
                                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                        @x2)))
                                                     (Prims.op_Star
                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                       @x2)
                                                      (Prims.op_Star
                                                       @x3
                                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                        @x2)))))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(443,4-443,10)
                                                   (forall ((@x18 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x18 Prims.unit)
                                                       ;; def=Pulse.Lib.Swap.Spec.fst(443,11-443,53); use=Pulse.Lib.Swap.Spec.fst(443,4-443,10)
                                                       (=
                                                        (Prims.op_Star
                                                         @x4
                                                         (Prims.op_Star
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                           @x2)
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                           @x2)))
                                                        (Prims.op_Star
                                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                          @x2)
                                                         (Prims.op_Star
                                                          @x4
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                           @x2)))))
                                                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(444,4-444,10)
                                                      (and
                                                       ;; def=Pulse.Lib.Swap.Spec.fst(444,11-444,53); use=Pulse.Lib.Swap.Spec.fst(444,4-444,10)
                                                       (or
                                                        label_11
                                                        ;; def=Pulse.Lib.Swap.Spec.fst(444,11-444,53); use=Pulse.Lib.Swap.Spec.fst(444,4-444,10)
                                                        (=
                                                         (Prims.op_Star
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                           @x2)
                                                          (Prims.op_Star
                                                           @x3
                                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                            @x2)))
                                                         (Prims.op_Star
                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                           @x2)
                                                          (Prims.op_Star
                                                           @x4
                                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                            @x2)))))
                                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(444,4-444,10)
                                                       (forall ((@x19 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x19 Prims.unit)
                                                           ;; def=Pulse.Lib.Swap.Spec.fst(444,11-444,53); use=Pulse.Lib.Swap.Spec.fst(444,4-444,10)
                                                           (=
                                                            (Prims.op_Star
                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                              @x2)
                                                             (Prims.op_Star
                                                              @x3
                                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                               @x2)))
                                                            (Prims.op_Star
                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                              @x2)
                                                             (Prims.op_Star
                                                              @x4
                                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                               @x2)))))
                                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                          (forall ((@x20 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x20 Prims.int)
                                                              ;; def=Pulse.Lib.Swap.Spec.fst(37,3-445,24); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                              (=
                                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                                @x2)
                                                               @x20))
                                                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                             (forall ((@x21 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x21 Prims.int)
                                                                 ;; def=Pulse.Lib.Swap.Spec.fst(38,3-445,37); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                 (=
                                                                  (Prims.op_Star
                                                                   @x3
                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                    @x2))
                                                                  @x21))
                                                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                (forall ((@x22 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType @x22 Prims.int)
                                                                    ;; def=Pulse.Lib.Swap.Spec.fst(38,6-445,50); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                    (=
                                                                     (Prims.op_Star
                                                                      @x4
                                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                       @x2))
                                                                     @x22))
                                                                   ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(445,4-445,20)
                                                                   (and
                                                                    ;; def=Pulse.Lib.Swap.Spec.fst(41,4-41,20); use=Pulse.Lib.Swap.Spec.fst(445,4-445,20)
                                                                    (or
                                                                     label_12
                                                                     ;; def=Pulse.Lib.Swap.Spec.fst(41,4-41,20); use=Pulse.Lib.Swap.Spec.fst(445,4-445,20)
                                                                     (=
                                                                      (Prims.op_Star
                                                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                                        @x2)
                                                                       (Prims.op_Star
                                                                        @x3
                                                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                         @x2)))
                                                                      (Prims.op_Star
                                                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                                        @x2)
                                                                       (Prims.op_Star
                                                                        @x4
                                                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                         @x2)))))
                                                                    ;; def=Pulse.Lib.Swap.Spec.fst(42,4-42,10); use=Pulse.Lib.Swap.Spec.fst(445,4-445,20)
                                                                    (or
                                                                     label_13
                                                                     ;; def=Pulse.Lib.Swap.Spec.fst(42,4-42,10); use=Pulse.Lib.Swap.Spec.fst(445,4-445,20)
                                                                     (not
                                                                      (=
                                                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                                        @x2)
                                                                       (BoxInt 0))))
                                                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(445,4-445,20)
                                                                    (forall ((@x23 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType @x23 Prims.unit)
                                                                        ;; def=Pulse.Lib.Swap.Spec.fst(44,11-46,3); use=Pulse.Lib.Swap.Spec.fst(445,4-445,20)
                                                                        (=
                                                                         (Prims.op_Star
                                                                          @x3
                                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                           @x2))
                                                                         (Prims.op_Star
                                                                          @x4
                                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                           @x2))))
                                                                       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(446,4-446,10)
                                                                       (and
                                                                        ;; def=Pulse.Lib.Swap.Spec.fst(446,11-446,37); use=Pulse.Lib.Swap.Spec.fst(446,4-446,10)
                                                                        (or
                                                                         label_14
                                                                         ;; def=Pulse.Lib.Swap.Spec.fst(446,11-446,37); use=Pulse.Lib.Swap.Spec.fst(446,4-446,10)
                                                                         (=
                                                                          (Prims.op_Star
                                                                           @x3
                                                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                            @x2))
                                                                          (Prims.op_Star
                                                                           @x4
                                                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                            @x2))))
                                                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(446,4-446,10)
                                                                        (forall ((@x24 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType @x24 Prims.unit)
                                                                            ;; def=Pulse.Lib.Swap.Spec.fst(446,11-446,37); use=Pulse.Lib.Swap.Spec.fst(446,4-446,10)
                                                                            (=
                                                                             (Prims.op_Star
                                                                              @x3
                                                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                               @x2))
                                                                             (Prims.op_Star
                                                                              @x4
                                                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                               @x2))))
                                                                           ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(447,4-447,10)
                                                                           (and
                                                                            ;; def=Pulse.Lib.Swap.Spec.fst(447,11-447,57); use=Pulse.Lib.Swap.Spec.fst(447,4-447,10)
                                                                            (or
                                                                             label_15
                                                                             ;; def=Pulse.Lib.Swap.Spec.fst(447,11-447,57); use=Pulse.Lib.Swap.Spec.fst(447,4-447,10)
                                                                             (=
                                                                              (Prims.op_Star
                                                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                @x2)
                                                                               (Prims.op_Star
                                                                                @x3
                                                                                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                                 @x2)))
                                                                              (Prims.op_Star
                                                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                @x2)
                                                                               (Prims.op_Star
                                                                                @x4
                                                                                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                 @x2)))))
                                                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(447,4-447,10)
                                                                            (forall ((@x25 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x25
                                                                                 Prims.unit)
                                                                                ;; def=Pulse.Lib.Swap.Spec.fst(447,11-447,57); use=Pulse.Lib.Swap.Spec.fst(447,4-447,10)
                                                                                (=
                                                                                 (Prims.op_Star
                                                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                   @x2)
                                                                                  (Prims.op_Star
                                                                                   @x3
                                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                                    @x2)))
                                                                                 (Prims.op_Star
                                                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                   @x2)
                                                                                  (Prims.op_Star
                                                                                   @x4
                                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                    @x2)))))
                                                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(448,4-448,10)
                                                                               (forall ((@x26 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x26
                                                                                    Prims.unit)
                                                                                   ;; def=Pulse.Lib.Swap.Spec.fst(448,11-448,57); use=Pulse.Lib.Swap.Spec.fst(448,4-448,10)
                                                                                   (=
                                                                                    (Prims.op_Star
                                                                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                      @x2)
                                                                                     (Prims.op_Star
                                                                                      @x3
                                                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                                       @x2)))
                                                                                    (Prims.op_Star
                                                                                     @x3
                                                                                     (Prims.op_Star
                                                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                       @x2)
                                                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                                       @x2)))))
                                                                                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(449,4-449,10)
                                                                                  (forall
                                                                                    ((@x27 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x27
                                                                                       Prims.unit)
                                                                                      ;; def=Pulse.Lib.Swap.Spec.fst(449,11-449,57); use=Pulse.Lib.Swap.Spec.fst(449,4-449,10)
                                                                                      (=
                                                                                       (Prims.op_Star
                                                                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                         @x2)
                                                                                        (Prims.op_Star
                                                                                         @x4
                                                                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                          @x2)))
                                                                                       (Prims.op_Star
                                                                                        (Prims.op_Star
                                                                                         @x4
                                                                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                          @x2))
                                                                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                         @x2))))
                                                                                     ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(450,4-450,10)
                                                                                     (and
                                                                                      ;; def=Pulse.Lib.Swap.Spec.fst(450,11-450,57); use=Pulse.Lib.Swap.Spec.fst(450,4-450,10)
                                                                                      (or
                                                                                       label_16
                                                                                       ;; def=Pulse.Lib.Swap.Spec.fst(450,11-450,57); use=Pulse.Lib.Swap.Spec.fst(450,4-450,10)
                                                                                       (=
                                                                                        (Prims.op_Star
                                                                                         @x3
                                                                                         (Prims.op_Star
                                                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                           @x2)
                                                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                                           @x2)))
                                                                                        (Prims.op_Star
                                                                                         (Prims.op_Star
                                                                                          @x4
                                                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                           @x2))
                                                                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                          @x2))))
                                                                                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(450,4-450,10)
                                                                                      (forall
                                                                                        ((@x28 Term))
                                                                                       (! (implies
                                                                                         (and
                                                                                          (HasType
                                                                                           @x28
                                                                                           Prims.unit)
                                                                                          ;; def=Pulse.Lib.Swap.Spec.fst(450,11-450,57); use=Pulse.Lib.Swap.Spec.fst(450,4-450,10)
                                                                                          (=
                                                                                           (Prims.op_Star
                                                                                            @x3
                                                                                            (Prims.op_Star
                                                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                              @x2)
                                                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l
                                                                                              @x2)))
                                                                                           (Prims.op_Star
                                                                                            (Prims.op_Star
                                                                                             @x4
                                                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                              @x2))
                                                                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                             @x2))))
                                                                                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(451,4-451,10)
                                                                                         (forall
                                                                                           ((@x29
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x29
                                                                                              Prims.unit)
                                                                                             ;; def=Pulse.Lib.Swap.Spec.fst(451,11-451,70); use=Pulse.Lib.Swap.Spec.fst(451,4-451,10)
                                                                                             (=
                                                                                              (Prims.op_Star
                                                                                               @x3
                                                                                               (Prims.op_Addition
                                                                                                (BoxInt
                                                                                                 1)
                                                                                                (Prims.op_Minus
                                                                                                 (Prims.op_Star
                                                                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                                   @x2)
                                                                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                                   @x2)))))
                                                                                              (Prims.op_Addition
                                                                                               @x3
                                                                                               (Prims.op_Minus
                                                                                                (Prims.op_Star
                                                                                                 (Prims.op_Star
                                                                                                  @x3
                                                                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                                   @x2))
                                                                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                                  @x2))))))
                                                                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(452,4-452,10)
                                                                                            (forall
                                                                                              ((@x30
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x30
                                                                                                 Prims.unit)
                                                                                                ;; def=Pulse.Lib.Swap.Spec.fst(452,11-452,91); use=Pulse.Lib.Swap.Spec.fst(452,4-452,10)
                                                                                                (=
                                                                                                 (Prims.op_Addition
                                                                                                  (Prims.op_Star
                                                                                                   (Prims.op_Star
                                                                                                    @x3
                                                                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                                     @x2))
                                                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                                    @x2))
                                                                                                  (Prims.op_Star
                                                                                                   (Prims.op_Star
                                                                                                    @x4
                                                                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                                     @x2))
                                                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                                    @x2)))
                                                                                                 (Prims.op_Star
                                                                                                  (Prims.op_Addition
                                                                                                   (Prims.op_Star
                                                                                                    @x4
                                                                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l
                                                                                                     @x2))
                                                                                                   (Prims.op_Star
                                                                                                    @x3
                                                                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n
                                                                                                     @x2)))
                                                                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                                   @x2))))
                                                                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                                               (forall
                                                                                                 ((@x31
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (HasType
                                                                                                   @x31
                                                                                                   Prims.int)
                                                                                                  ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                                                  (Valid
                                                                                                   ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
                                                                                                   (ApplyTT
                                                                                                    @x14
                                                                                                    @x31)))
                                                                                                 :qid
                                                                                                  @query.38)))
                                                                                              :qid
                                                                                               @query.37)))
                                                                                           :qid
                                                                                            @query.36)))
                                                                                        :qid
                                                                                         @query.35))))
                                                                                    :qid @query.34)))
                                                                                 :qid @query.33)))
                                                                              :qid @query.32))))
                                                                          :qid @query.31))))
                                                                      :qid @query.30))))
                                                                  :qid @query.29)))
                                                               :qid @query.28)))
                                                            :qid @query.27)))
                                                         :qid @query.26))))
                                                     :qid @query.25)))
                                                  :qid @query.24)))
                                               :qid @query.23))))
                                           :qid @query.22)))))
                                      :qid @query.11)))
                                   :qid @query.10)))
                                :qid @query.9))))
                            :qid @query.8))))
                        :qid @query.7)))
                     :qid @query.6)))
                  :qid @query.5))))
              :qid @query.4)))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.gauss, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (l: Prims.pos).
;   (n > 0 ==> n >= 0) /\ (forall (any_result: Prims.pos). n == any_result ==> l > 0 ==> l >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let gauss’
(push) ;; push{0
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(420,13-420,14)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.pos)
           ;; def=Pulse.Lib.Swap.Spec.fst(101,3-418,4); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
           (= @x0 @x2)
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(420,15-420,16)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(429,2-454,5)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.gauss, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.iter_fun (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.jump (Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.jump@tok () Term)
(declare-fun Pulse.Lib.Swap.Spec.nat_up_to (Term) Term)
; _: t -> Prims.GTot t
(declare-fun Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 (Term Universe) Term)
; n: pos -> l: nat -> x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2 () Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Swap.Spec.jump@tok))
  :named @kick_partial_app_ada738780ea127968515eeccddea1553))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
; x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee (Term) Term)
; kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1))
     ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
        (HasType (ApplyTT @x0 @x2) (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
       :pattern ((ApplyTT @x0 @x2))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))






(declare-fun Tm_refine_bb1e43edac75ea9972026288e1800516 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(463,12-465,3); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_bb1e43edac75ea9972026288e1800516 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_bb1e43edac75ea9972026288e1800516 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bb1e43edac75ea9972026288e1800516))
  :named refinement_kinding_Tm_refine_bb1e43edac75ea9972026288e1800516))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(463,12-465,3); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bb1e43edac75ea9972026288e1800516 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Spec.fst(463,12-465,3); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
      (=
       (Pulse.Lib.Swap.Spec.iter_fun
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x2)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
        @x4
        @x5)
       (Pulse.Lib.Swap.Spec.iter_fun
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x2)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
        @x6
        @x5))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_bb1e43edac75ea9972026288e1800516 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_bb1e43edac75ea9972026288e1800516))
  :named refinement_interpretation_Tm_refine_bb1e43edac75ea9972026288e1800516))
; haseq for Tm_refine_bb1e43edac75ea9972026288e1800516
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(463,12-465,3); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bb1e43edac75ea9972026288e1800516 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_bb1e43edac75ea9972026288e1800516 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_bb1e43edac75ea9972026288e1800516))
  :named haseqTm_refine_bb1e43edac75ea9972026288e1800516))










; Encoding query formula : forall (n: Prims.pos)
;   (l: Prims.pos)
;   (b: Pulse.Lib.Swap.Spec.bezout n l)
;   (x: Pulse.Lib.Swap.Spec.nat_up_to n)
;   (k1: Prims.nat)
;   (k2: Prims.nat).
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Type0).
;           Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==>
;           (n > 0 ==> n >= 0) /\
;           (forall (any_result: Prims.pos).
;               n == any_result ==>
;               (forall (any_result: Type0).
;                   Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==>
;                   (l > 0 ==> l >= 0) /\
;                   (forall (any_result: Prims.pos).
;                       l == any_result ==>
;                       (forall (any_result:
;                           (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                               -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                           Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;                           (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                               Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k1 x ==
;                               any_result ==>
;                               (n > 0 ==> n >= 0) /\
;                               (forall (any_result: Prims.pos).
;                                   n == any_result ==>
;                                   (forall (any_result: Type0).
;                                       Pulse.Lib.Swap.Spec.nat_up_to n == any_result ==>
;                                       (l > 0 ==> l >= 0) /\
;                                       (forall (any_result: Prims.pos).
;                                           l == any_result ==>
;                                           (forall (any_result:
;                                               (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                                                   -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                                               Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;                                               (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                                   Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                         n
;                                                         l)
;                                                     k2
;                                                     x ==
;                                                   any_result ==>
;                                                   (forall (any_result: Prims.prop).
;                                                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                             n
;                                                             l)
;                                                         k1
;                                                         x ==
;                                                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                             n
;                                                             l)
;                                                         k2
;                                                         x ==
;                                                       any_result ==>
;                                                       (n > 0 ==> n >= 0) /\
;                                                       (forall (any_result: Prims.pos).
;                                                           n == any_result ==>
;                                                           (forall (any_result: Type0).
;                                                               Pulse.Lib.Swap.Spec.nat_up_to n ==
;                                                               any_result ==>
;                                                               (n > 0 ==> n >= 0) /\
;                                                               (forall (any_result: Prims.pos).
;                                                                   n == any_result ==>
;                                                                   (forall (any_result: Type0).
;                                                                       Pulse.Lib.Swap.Spec.nat_up_to n
;                                                                        ==
;                                                                       any_result ==>
;                                                                       (l > 0 ==> l >= 0) /\
;                                                                       (forall (any_result:
;                                                                           Prims.pos).
;                                                                           l == any_result ==>
;                                                                           (forall (any_result:
;                                                                               (
;                                                                                     x:
;                                                                                       Pulse.Lib.Swap.Spec.nat_up_to
;                                                                                         n
;                                                                                   -> Prims.GTot
;                                                                                     (Pulse.Lib.Swap.Spec.nat_up_to
;                                                                                         n))).
;                                                                               Pulse.Lib.Swap.Spec.jump
;                                                                                 n
;                                                                                 l ==
;                                                                               any_result ==>
;                                                                               (forall (any_result:
;                                                                                   Pulse.Lib.Swap.Spec.nat_up_to
;                                                                                     n).
;                                                                                   Pulse.Lib.Swap.Spec.iter_fun
;                                                                                     (Pulse.Lib.Swap.Spec.jump
;                                                                                         n
;                                                                                         l)
;                                                                                     k1
;                                                                                     x ==
;                                                                                   any_result ==>
;                                                                                   (n > 0 ==> n >= 0) /\
;                                                                                   (forall (any_result:
;                                                                                       Prims.pos).
;                                                                                       n ==
;                                                                                       any_result ==>
;                                                                                       (forall (any_result:
;                                                                                           Type0).
;                                                                                           Pulse.Lib.Swap.Spec.nat_up_to
;                                                                                             n ==
;                                                                                           any_result ==>
;                                                                                           l > 0 ==>
;                                                                                           l >= 0))))
;                                                                       ))))) /\
;                                                       (forall (_:
;                                                           Prims.squash (Pulse.Lib.Swap.Spec.iter_fun
;                                                                 (Pulse.Lib.Swap.Spec.jump n l)
;                                                                 k1
;                                                                 x ==
;                                                               Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                                     n
;                                                                     l)
;                                                                 k2
;                                                                 x)).
;                                                           (* - Could not prove post-condition *)
;                                                           b.q_n > 0 ==>
;                                                           (forall (any_result: Prims.nat).
;                                                               b.q_n == any_result ==>
;                                                               (b.q_n >= 0 ==> b.q_n <> 0) /\
;                                                               (forall (return_val: Prims.nonzero).
;                                                                   return_val == b.q_n ==>
;                                                                   b.q_n == return_val ==>
;                                                                   (forall (any_result: Prims.int).
;                                                                       k1 % b.q_n == any_result ==>
;                                                                       (forall (any_result:
;                                                                           Prims.nat).
;                                                                           b.q_n == any_result ==>
;                                                                           b.q_n >= 0 ==> b.q_n <> 0)
;                                                                   ))))))))))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k1 x ==
;       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k2 x /\
;       (forall (pure_result: Prims.unit). b.q_n > 0 /\ k1 % b.q_n == k2 % b.q_n ==> p pure_result) ==>
;       (l > 0 ==> l >= 0) /\
;       (forall (any_result: Prims.pos).
;           l == any_result ==>
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k1 x == (x + k1 * l) % n ==>
;               (l > 0 ==> l >= 0) /\
;               (forall (any_result: Prims.pos).
;                   l == any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k2 x ==
;                       (x + k2 * l) % n ==>
;                       (x + k1 * l) % n == (x + k2 * l) % n /\
;                       (forall (ghost_result: Prims.int).
;                           x + k1 * l - (x + k2 * l) == ghost_result * n ==>
;                           (forall (pure_result: Prims.unit).
;                               (k1 + - k2) * l == k1 * l + - k2 * l ==>
;                               (k1 + - k2) * l == ghost_result * n /\
;                               (forall (ghost_result: Prims.int).
;                                   k1 + - k2 == ghost_result * b.q_n ==>
;                                   (forall (any_result: Prims.nat).
;                                       b.q_n == any_result ==>
;                                       (b.q_n >= 0 ==> b.q_n > 0) /\
;                                       (forall (return_val: Prims.pos).
;                                           return_val == b.q_n ==>
;                                           b.q_n == return_val ==>
;                                           k1 - k2 == ghost_result * b.q_n /\
;                                           (forall (pure_result: Prims.unit).
;                                               k1 % b.q_n == k2 % b.q_n ==> p pure_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let jump_iter_mod_q_inj_weak’
(push) ;; push{0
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
       (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
       (HasType @x4 Prims.nat)
       (HasType @x5 Prims.nat))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,19-464,20)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.pos)
           ;; def=Pulse.Lib.Swap.Spec.fst(189,15-457,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (= @x0 @x6))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Tm_type U_zero))
              ;; def=Prims.fst(160,31-160,32); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
              (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x7))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,19-464,20)
               (or
                label_2
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.pos)
                  ;; def=Pulse.Lib.Swap.Spec.fst(189,15-457,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                  (= @x0 @x8))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 (Tm_type U_zero))
                     ;; def=Pulse.Lib.Swap.Spec.fst(179,4-194,17); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                     (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x9))
                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,21-464,22)
                      (or
                       label_3
                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 Prims.pos)
                         ;; def=Pulse.Lib.Swap.Spec.fst(193,3-458,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                         (= @x1 @x10))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType @x11 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0))
                            ;; def=Pulse.Lib.Swap.Spec.fst(180,3-464,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                            (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x11))
                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                           (forall ((@x12 Term))
                            (! (implies
                              (and
                               (HasType @x12 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
                               ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                               (=
                                (Pulse.Lib.Swap.Spec.iter_fun
                                 U_zero
                                 (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                 (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                                 @x4
                                 @x3)
                                @x12))
                              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                              (and
                               (implies
                                ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,47-464,48)
                                (or
                                 label_4
                                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType @x13 Prims.pos)
                                   ;; def=Pulse.Lib.Swap.Spec.fst(189,15-457,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                   (= @x0 @x13))
                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType @x14 (Tm_type U_zero))
                                      ;; def=Pulse.Lib.Swap.Spec.fst(179,4-194,17); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                      (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) @x14))
                                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                     (and
                                      (implies
                                       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,49-464,50)
                                       (or
                                        label_5
                                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                        (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                      (forall ((@x15 Term))
                                       (! (implies
                                         (and
                                          (HasType @x15 Prims.pos)
                                          ;; def=Pulse.Lib.Swap.Spec.fst(193,3-458,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                          (= @x1 @x15))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x16
                                              (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0))
                                             ;; def=Pulse.Lib.Swap.Spec.fst(180,3-464,51); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                             (=
                                              (ApplyTT
                                               (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0)
                                               @x1)
                                              @x16))
                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                            (forall ((@x17 Term))
                                             (! (implies
                                               (and
                                                (HasType @x17 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
                                                ;; def=Prims.fst(160,48-160,49); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                (=
                                                 (Pulse.Lib.Swap.Spec.iter_fun
                                                  U_zero
                                                  (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                  (ApplyTT
                                                   (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0)
                                                   @x1)
                                                  @x5
                                                  @x3)
                                                 @x17))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                               (forall ((@x18 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x18 Prims.prop)
                                                   ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                   (=
                                                    (Prims.eq2
                                                     U_zero
                                                     (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                     (Pulse.Lib.Swap.Spec.iter_fun
                                                      U_zero
                                                      (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                      (ApplyTT
                                                       (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0)
                                                       @x1)
                                                      @x4
                                                      @x3)
                                                     (Pulse.Lib.Swap.Spec.iter_fun
                                                      U_zero
                                                      (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                      (ApplyTT
                                                       (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0)
                                                       @x1)
                                                      @x5
                                                      @x3))
                                                    @x18))
                                                  ;; def=Pulse.Lib.Swap.Spec.fst(470,2-475,29); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                  (and
                                                   (implies
                                                    ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                    (>
                                                     (BoxInt_proj_0 @x0)
                                                     (BoxInt_proj_0 (BoxInt 0)))
                                                    ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,19-464,20)
                                                    (or
                                                     label_6
                                                     ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                     (>=
                                                      (BoxInt_proj_0 @x0)
                                                      (BoxInt_proj_0 (BoxInt 0)))))
                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                   (forall ((@x19 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x19 Prims.pos)
                                                       ;; def=Pulse.Lib.Swap.Spec.fst(189,15-457,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                       (= @x0 @x19))
                                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                      (forall ((@x20 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x20 (Tm_type U_zero))
                                                          ;; def=Prims.fst(160,31-160,32); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                          (=
                                                           (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                           @x20))
                                                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                         (and
                                                          (implies
                                                           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                           (>
                                                            (BoxInt_proj_0 @x0)
                                                            (BoxInt_proj_0 (BoxInt 0)))
                                                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,19-464,20)
                                                           (or
                                                            label_7
                                                            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                            (>=
                                                             (BoxInt_proj_0 @x0)
                                                             (BoxInt_proj_0 (BoxInt 0)))))
                                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                          (forall ((@x21 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x21 Prims.pos)
                                                              ;; def=Pulse.Lib.Swap.Spec.fst(189,15-457,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                              (= @x0 @x21))
                                                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                             (forall ((@x22 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x22 (Tm_type U_zero))
                                                                 ;; def=Pulse.Lib.Swap.Spec.fst(179,4-194,17); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                 (=
                                                                  (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                                                  @x22))
                                                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                (and
                                                                 (implies
                                                                  ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                  (>
                                                                   (BoxInt_proj_0 @x1)
                                                                   (BoxInt_proj_0 (BoxInt 0)))
                                                                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,21-464,22)
                                                                  (or
                                                                   label_8
                                                                   ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                   (>=
                                                                    (BoxInt_proj_0 @x1)
                                                                    (BoxInt_proj_0 (BoxInt 0)))))
                                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                 (forall ((@x23 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType @x23 Prims.pos)
                                                                     ;; def=Pulse.Lib.Swap.Spec.fst(193,3-458,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                     (= @x1 @x23))
                                                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                    (forall ((@x24 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType
                                                                         @x24
                                                                         (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
                                                                          @x0))
                                                                        ;; def=Pulse.Lib.Swap.Spec.fst(180,3-464,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                        (=
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           Pulse.Lib.Swap.Spec.jump@tok
                                                                           @x0)
                                                                          @x1)
                                                                         @x24))
                                                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                       (forall ((@x25 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType
                                                                            @x25
                                                                            (Pulse.Lib.Swap.Spec.nat_up_to
                                                                             @x0))
                                                                           ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                           (=
                                                                            (Pulse.Lib.Swap.Spec.iter_fun
                                                                             U_zero
                                                                             (Pulse.Lib.Swap.Spec.nat_up_to
                                                                              @x0)
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               Pulse.Lib.Swap.Spec.jump@tok
                                                                               @x0)
                                                                              @x1)
                                                                             @x4
                                                                             @x3)
                                                                            @x25))
                                                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                          (and
                                                                           (implies
                                                                            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                            (>
                                                                             (BoxInt_proj_0 @x0)
                                                                             (BoxInt_proj_0
                                                                              (BoxInt 0)))
                                                                            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,47-464,48)
                                                                            (or
                                                                             label_9
                                                                             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                             (>=
                                                                              (BoxInt_proj_0 @x0)
                                                                              (BoxInt_proj_0
                                                                               (BoxInt 0)))))
                                                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                           (forall ((@x26 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x26
                                                                                Prims.pos)
                                                                               ;; def=Pulse.Lib.Swap.Spec.fst(189,15-457,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                               (= @x0 @x26))
                                                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                              (forall ((@x27 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x27
                                                                                   (Tm_type U_zero))
                                                                                  ;; def=Pulse.Lib.Swap.Spec.fst(179,4-194,17); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                                  (=
                                                                                   (Pulse.Lib.Swap.Spec.nat_up_to
                                                                                    @x0)
                                                                                   @x27)
                                                                                  ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                                  (>
                                                                                   (BoxInt_proj_0
                                                                                    @x1)
                                                                                   (BoxInt_proj_0
                                                                                    (BoxInt 0))))
                                                                                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(464,49-464,50)
                                                                                 (or
                                                                                  label_10
                                                                                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                                  (>=
                                                                                   (BoxInt_proj_0
                                                                                    @x1)
                                                                                   (BoxInt_proj_0
                                                                                    (BoxInt 0)))))
                                                                                :qid @query.22)))
                                                                             :qid @query.21))))
                                                                         :qid @query.20)))
                                                                      :qid @query.19)))
                                                                   :qid @query.18))))
                                                               :qid @query.17)))
                                                            :qid @query.16))))
                                                        :qid @query.15)))
                                                     :qid @query.14))
                                                   ;; def=Pulse.Lib.Swap.Spec.fst(470,2-475,29); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                   (forall ((@x19 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x19
                                                        (Tm_refine_bb1e43edac75ea9972026288e1800516
                                                         @x0
                                                         @x1
                                                         @x4
                                                         @x3
                                                         @x5))
                                                       ;; def=Pulse.Lib.Swap.Spec.fst(467,4-467,13); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                       (>
                                                        (BoxInt_proj_0
                                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                          @x2))
                                                        (BoxInt_proj_0 (BoxInt 0))))
                                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                      (forall ((@x20 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x20 Prims.nat)
                                                          ;; def=Prims.fst(659,23-659,30); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                          (=
                                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                            @x2)
                                                           @x20))
                                                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                         (and
                                                          (implies
                                                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                           (>=
                                                            (BoxInt_proj_0
                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                              @x2))
                                                            (BoxInt_proj_0 (BoxInt 0)))
                                                           ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(468,9-468,14)
                                                           (or
                                                            label_11
                                                            ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                            (not
                                                             (=
                                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                               @x2)
                                                              (BoxInt 0)))))
                                                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                          (forall ((@x21 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x21 Prims.nonzero)
                                                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                              (=
                                                               @x21
                                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                @x2))
                                                              ;; def=Pulse.Lib.Swap.Spec.fst(466,11-469,3); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                              (=
                                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                @x2)
                                                               @x21))
                                                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                             (forall ((@x22 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x22 Prims.int)
                                                                 ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                 (=
                                                                  (Prims.op_Modulus
                                                                   @x4
                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                    @x2))
                                                                  @x22))
                                                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                (forall ((@x23 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType @x23 Prims.nat)
                                                                    ;; def=Prims.fst(659,23-659,30); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                    (=
                                                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                      @x2)
                                                                     @x23)
                                                                    ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                    (>=
                                                                     (BoxInt_proj_0
                                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                       @x2))
                                                                     (BoxInt_proj_0 (BoxInt 0))))
                                                                   ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(468,23-468,28)
                                                                   (or
                                                                    label_12
                                                                    ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                                                    (not
                                                                     (=
                                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                       @x2)
                                                                      (BoxInt 0)))))
                                                                  :qid @query.27)))
                                                               :qid @query.26)))
                                                            :qid @query.25))))
                                                        :qid @query.24)))
                                                     :qid @query.23))))
                                                 :qid @query.13)))
                                              :qid @query.12)))
                                           :qid @query.11)))
                                        :qid @query.10))))
                                    :qid @query.9)))
                                 :qid @query.8))))
                             :qid @query.7)))
                          :qid @query.6)))
                       :qid @query.5))))
                   :qid @query.4)))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Swap.Spec.fst(463,12-465,3); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (=
            (Pulse.Lib.Swap.Spec.iter_fun
             U_zero
             (Pulse.Lib.Swap.Spec.nat_up_to @x0)
             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
             @x4
             @x3)
            (Pulse.Lib.Swap.Spec.iter_fun
             U_zero
             (Pulse.Lib.Swap.Spec.nat_up_to @x0)
             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
             @x5
             @x3))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_13 (HasType @x7 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(467,4-467,13); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
               (or
                label_14
                ;; def=Pulse.Lib.Swap.Spec.fst(467,4-467,13); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                (>
                 (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                 (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Pulse.Lib.Swap.Spec.fst(468,4-468,28); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
               (or
                label_15
                ;; def=Pulse.Lib.Swap.Spec.fst(468,4-468,28); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                (=
                 (Prims.op_Modulus @x4 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                 (Prims.op_Modulus @x5 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                (ApplyTT @x6 @x7)))
             :qid @query.29)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,14-470,15)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,14-470,15)
            (or
             label_16
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,14-470,15)
             (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.pos)
               ;; def=Pulse.Lib.Swap.Spec.fst(240,3-458,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
               (= @x1 @x7))
              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(470,2-470,11)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.unit)
                  ;; def=Pulse.Lib.Swap.Spec.fst(244,11-244,70); use=Pulse.Lib.Swap.Spec.fst(470,2-470,11)
                  (=
                   (Pulse.Lib.Swap.Spec.iter_fun
                    U_zero
                    (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                    (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                    @x4
                    @x3)
                   (Prims.op_Modulus (Prims.op_Addition @x3 (Prims.op_Star @x4 @x1)) @x0)))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(471,14-471,15)
                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(471,14-471,15)
                   (or
                    label_17
                    ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(471,14-471,15)
                    (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 Prims.pos)
                      ;; def=Pulse.Lib.Swap.Spec.fst(240,3-458,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                      (= @x1 @x9))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(471,2-471,11)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 Prims.unit)
                         ;; def=Pulse.Lib.Swap.Spec.fst(244,11-244,70); use=Pulse.Lib.Swap.Spec.fst(471,2-471,11)
                         (=
                          (Pulse.Lib.Swap.Spec.iter_fun
                           U_zero
                           (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                           @x5
                           @x3)
                          (Prims.op_Modulus (Prims.op_Addition @x3 (Prims.op_Star @x5 @x1)) @x0)))
                        ;; def=Prims.fst(453,29-453,100); use=Pulse.Lib.Swap.Spec.fst(472,11-472,22)
                        (and
                         ;; def=Pulse.Lib.Swap.Spec.fst(394,12-394,30); use=Pulse.Lib.Swap.Spec.fst(472,11-472,22)
                         (or
                          label_18
                          ;; def=Pulse.Lib.Swap.Spec.fst(394,12-394,30); use=Pulse.Lib.Swap.Spec.fst(472,11-472,22)
                          (=
                           (Prims.op_Modulus (Prims.op_Addition @x3 (Prims.op_Star @x4 @x1)) @x0)
                           (Prims.op_Modulus (Prims.op_Addition @x3 (Prims.op_Star @x5 @x1)) @x0)))
                         ;; def=Prims.fst(453,36-453,100); use=Pulse.Lib.Swap.Spec.fst(472,11-472,22)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 Prims.int)
                             ;; def=Pulse.Lib.Swap.Spec.fst(395,21-395,37); use=Pulse.Lib.Swap.Spec.fst(472,11-472,22)
                             (=
                              (Prims.op_Subtraction
                               (Prims.op_Addition @x3 (Prims.op_Star @x4 @x1))
                               (Prims.op_Addition @x3 (Prims.op_Star @x5 @x1)))
                              (Prims.op_Star @x11 @x0)))
                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(473,2-473,8)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Prims.unit)
                                ;; def=Pulse.Lib.Swap.Spec.fst(473,9-473,51); use=Pulse.Lib.Swap.Spec.fst(473,2-473,8)
                                (=
                                 (Prims.op_Star (Prims.op_Addition @x4 (Prims.op_Minus @x5)) @x1)
                                 (Prims.op_Addition
                                  (Prims.op_Star @x4 @x1)
                                  (Prims.op_Minus (Prims.op_Star @x5 @x1)))))
                               ;; def=Prims.fst(453,29-453,100); use=Pulse.Lib.Swap.Spec.fst(474,11-474,16)
                               (and
                                ;; def=Pulse.Lib.Swap.Spec.fst(423,12-425,3); use=Pulse.Lib.Swap.Spec.fst(474,11-474,16)
                                (or
                                 label_19
                                 ;; def=Pulse.Lib.Swap.Spec.fst(423,12-425,3); use=Pulse.Lib.Swap.Spec.fst(474,11-474,16)
                                 (=
                                  (Prims.op_Star (Prims.op_Addition @x4 (Prims.op_Minus @x5)) @x1)
                                  (Prims.op_Star @x11 @x0)))
                                ;; def=Prims.fst(453,36-453,100); use=Pulse.Lib.Swap.Spec.fst(474,11-474,16)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (and
                                    (HasType @x13 Prims.int)
                                    ;; def=Pulse.Lib.Swap.Spec.fst(427,4-427,19); use=Pulse.Lib.Swap.Spec.fst(474,11-474,16)
                                    (=
                                     (Prims.op_Addition @x4 (Prims.op_Minus @x5))
                                     (Prims.op_Star
                                      @x13
                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))))
                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (and
                                       (HasType @x14 Prims.nat)
                                       ;; def=Pulse.Lib.Swap.Spec.fst(406,6-475,20); use=Pulse.Lib.Swap.Spec.fst(475,2-475,20)
                                       (=
                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
                                        @x14))
                                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                      (and
                                       (implies
                                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(475,15-475,20)
                                        (>=
                                         (BoxInt_proj_0
                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                                         (BoxInt_proj_0 (BoxInt 0)))
                                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(475,15-475,20)
                                        (or
                                         label_20
                                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(475,15-475,20)
                                         (>
                                          (BoxInt_proj_0
                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                                          (BoxInt_proj_0 (BoxInt 0)))))
                                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                       (forall ((@x15 Term))
                                        (! (implies
                                          (and
                                           (HasType @x15 Prims.pos)
                                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                           (=
                                            @x15
                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
                                           ;; def=Pulse.Lib.Swap.Spec.fst(406,3-475,20); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
                                           (=
                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
                                            @x15))
                                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(475,2-475,14)
                                          (and
                                           ;; def=Pulse.Lib.Swap.Spec.fst(410,12-410,30); use=Pulse.Lib.Swap.Spec.fst(475,2-475,14)
                                           (or
                                            label_21
                                            ;; def=Pulse.Lib.Swap.Spec.fst(410,12-410,30); use=Pulse.Lib.Swap.Spec.fst(475,2-475,14)
                                            (=
                                             (Prims.op_Subtraction @x4 @x5)
                                             (Prims.op_Star
                                              @x13
                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))))
                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(475,2-475,14)
                                           (forall ((@x16 Term))
                                            (! (implies
                                              (and
                                               (HasType @x16 Prims.unit)
                                               ;; def=Pulse.Lib.Swap.Spec.fst(411,11-411,29); use=Pulse.Lib.Swap.Spec.fst(475,2-475,14)
                                               (=
                                                (Prims.op_Modulus
                                                 @x4
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                  @x2))
                                                (Prims.op_Modulus
                                                 @x5
                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                  @x2))))
                                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(475,2-475,14)
                                              (Valid
                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(475,2-475,14)
                                               (ApplyTT @x6 @x16)))
                                             :qid @query.39))))
                                         :qid @query.38))))
                                     :qid @query.37)))
                                  :qid @query.36))))
                              :qid @query.35)))
                           :qid @query.34))))
                       :qid @query.33)))
                    :qid @query.32))))
                :qid @query.31)))
             :qid @query.30))))
         :qid @query.28))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_iter_mod_q_inj_weak, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (l: Prims.pos).
;   (n > 0 ==> n >= 0) /\ (forall (any_result: Prims.pos). n == any_result ==> l > 0 ==> l >= 0) /\
;   (forall (b: Pulse.Lib.Swap.Spec.bezout n l).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let jump_iter_mod_q_inj_weak’
(push) ;; push{0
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos))
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(459,13-459,14)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.pos)
           ;; def=Pulse.Lib.Swap.Spec.fst(101,3-457,4); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (= @x0 @x2)
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(459,15-459,16)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
         :qid @query.1))
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(460,16-460,17)
          (or
           label_3
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(470,2-475,29)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_iter_mod_q_inj_weak, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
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
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
(push) ;; push{1
(declare-fun label_28 () Bool)
(declare-fun label_27 () Bool)
(declare-fun label_26 () Bool)
(declare-fun label_25 () Bool)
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
; x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee (Term) Term)
; kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1))
     ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
        (HasType (ApplyTT @x0 @x2) (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
       :pattern ((ApplyTT @x0 @x2))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))

















; Encoding query formula : forall (n: Prims.nat)
;   (l: Prims.nat)
;   (b: Pulse.Lib.Swap.Spec.bezout_t)
;   (i1: Prims.nat)
;   (i2: Prims.nat)
;   (k1: Prims.nat)
;   (k2: Prims.nat).
;   (n > 0 /\ l > 0 /\ Pulse.Lib.Swap.Spec.bezout_prop n l b /\ i1 < b.d /\ i2 < b.d /\ k1 < b.q_n /\
;     k2 < b.q_n ==>
;     (n >= 0 ==> n > 0) /\
;     (forall (any_result: Prims.nat).
;         n == any_result ==>
;         (forall (any_result:
;             (x: Pulse.Lib.Swap.Spec.nat_up_to n -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;             Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;             i1 < n /\
;             (forall (any_result: Prims.nat).
;                 i1 == any_result ==>
;                 (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                     Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k1 i1 == any_result ==>
;                     (n >= 0 ==> n > 0) /\
;                     (forall (any_result: Prims.nat).
;                         n == any_result ==>
;                         (forall (any_result:
;                             (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                                 -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                             Pulse.Lib.Swap.Spec.jump n l == any_result ==> i2 < n))))))) /\
;   (forall (any_result: Prims.prop).
;       (n > 0) /\ (l > 0) /\ Pulse.Lib.Swap.Spec.bezout_prop n l b /\ (i1 < b.d) /\ (i2 < b.d) /\
;       (k1 < b.q_n) /\
;       (k2 < b.q_n) /\
;       (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k1 i1 ==
;         Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k2 i2) ==
;       any_result ==>
;       n > 0 /\ l > 0 /\ Pulse.Lib.Swap.Spec.bezout_prop n l b /\ i1 < b.d /\ i2 < b.d /\ k1 < b.q_n /\
;       k2 < b.q_n ==>
;       (n >= 0 ==> n > 0) /\
;       (forall (any_result: Prims.nat).
;           n == any_result ==>
;           (forall (any_result:
;               (x: Pulse.Lib.Swap.Spec.nat_up_to n -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;               Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;               i1 < n /\
;               (forall (any_result: Prims.nat).
;                   i1 == any_result ==>
;                   (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k1 i1 ==
;                       any_result ==>
;                       (n >= 0 ==> n > 0) /\
;                       (forall (any_result: Prims.nat).
;                           n == any_result ==>
;                           (forall (any_result:
;                               (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                                   -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                               Pulse.Lib.Swap.Spec.jump n l == any_result ==> i2 < n))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       n > 0 /\ l > 0 /\ Pulse.Lib.Swap.Spec.bezout_prop n l b /\ i1 < b.d /\ i2 < b.d /\ k1 < b.q_n /\
;       k2 < b.q_n /\
;       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k1 i1 ==
;       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k2 i2 /\
;       (forall (pure_result: Prims.unit). i1 == i2 /\ k1 == k2 ==> p pure_result) ==>
;       (n >= 0 ==> n > 0) /\
;       (forall (any_result: Prims.nat).
;           n == any_result ==>
;           Pulse.Lib.Swap.Spec.bezout_prop n l b /\
;           (forall (any_result: Pulse.Lib.Swap.Spec.bezout_t).
;               b == any_result ==>
;               i1 < n /\
;               (forall (any_result: Prims.nat).
;                   i1 == any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k1 i1 % b.d ==
;                       i1 % b.d ==>
;                       (n >= 0 ==> n > 0) /\
;                       (forall (any_result: Prims.nat).
;                           n == any_result ==>
;                           Pulse.Lib.Swap.Spec.bezout_prop n l b /\
;                           (forall (any_result: Pulse.Lib.Swap.Spec.bezout_t).
;                               b == any_result ==>
;                               i2 < n /\
;                               (forall (any_result: Prims.nat).
;                                   i2 == any_result ==>
;                                   (forall (pure_result: Prims.unit).
;                                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l)
;                                         k2
;                                         i2 %
;                                       b.d ==
;                                       i2 % b.d ==>
;                                       (forall (any_result: Prims.pos).
;                                           b.d == any_result ==>
;                                           i1 < b.d /\
;                                           (forall (pure_result: Prims.unit).
;                                               i1 % b.d == i1 ==>
;                                               (forall (any_result: Prims.pos).
;                                                   b.d == any_result ==>
;                                                   i2 < b.d /\
;                                                   (forall (pure_result: Prims.unit).
;                                                       i2 % b.d == i2 ==>
;                                                       (n >= 0 ==> n > 0) /\
;                                                       (forall (any_result: Prims.nat).
;                                                           n == any_result ==>
;                                                           (l >= 0 ==> l > 0) /\
;                                                           (forall (any_result: Prims.nat).
;                                                               l == any_result ==>
;                                                               Pulse.Lib.Swap.Spec.bezout_prop n l b /\
;                                                               (forall (any_result:
;                                                                   Pulse.Lib.Swap.Spec.bezout_t).
;                                                                   b == any_result ==>
;                                                                   i1 < n /\
;                                                                   (forall (any_result: Prims.nat).
;                                                                       i1 == any_result ==>
;                                                                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                                             n
;                                                                             l)
;                                                                         k1
;                                                                         i1 ==
;                                                                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump
;                                                                             n
;                                                                             l)
;                                                                         k2
;                                                                         i1 /\
;                                                                       (forall (pure_result:
;                                                                           Prims.unit).
;                                                                           b.q_n > 0 /\
;                                                                           k1 % b.q_n == k2 % b.q_n ==>
;                                                                           (forall (any_result:
;                                                                               Prims.nat).
;                                                                               b.q_n == any_result ==>
;                                                                               (b.q_n >= 0 ==>
;                                                                                 b.q_n > 0) /\
;                                                                               (forall (return_val:
;                                                                                   Prims.pos).
;                                                                                   return_val ==
;                                                                                   b.q_n ==>
;                                                                                   b.q_n ==
;                                                                                   return_val ==>
;                                                                                   k1 < b.q_n /\
;                                                                                   (forall (pure_result:
;                                                                                       Prims.unit).
;                                                                                       k1 % b.q_n ==
;                                                                                       k1 ==>
;                                                                                       (forall (any_result:
;                                                                                           Prims.nat)
;                                                                                         .
;                                                                                           b.q_n ==
;                                                                                           any_result ==>
;                                                                                           (b.q_n >=
;                                                                                             0 ==>
;                                                                                             b.q_n >
;                                                                                             0) /\
;                                                                                           (forall (return_val:
;                                                                                               Prims.pos)
;                                                                                             .
;                                                                                               return_val ==
;                                                                                               b.q_n ==>
;                                                                                               b.q_n ==
;                                                                                               return_val ==>
;                                                                                               k2 <
;                                                                                               b.q_n /\
;                                                                                               (forall
;                                                                                                   (pure_result:
;                                                                                                   Prims.unit)
;                                                                                                 .
;                                                                                                   k2 %
;                                                                                                   b
;                                                                                                     .q_n ==
;                                                                                                   k2 ==>
;                                                                                                   p pure_result
;                                                                                                   ))
;                                                                                       ))))))))))))))
;                               ))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let jump_iter_inj’
(push) ;; push{0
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
       (HasType @x1 Prims.nat)
       (HasType @x2 Pulse.Lib.Swap.Spec.bezout_t)
       (HasType @x3 Prims.nat)
       (HasType @x4 Prims.nat)
       (HasType @x5 Prims.nat)
       (HasType @x6 Prims.nat))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Spec.fst(485,4-491,14); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
        (and
         ;; def=Pulse.Lib.Swap.Spec.fst(485,4-485,9); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Pulse.Lib.Swap.Spec.fst(486,4-486,9); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
         (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
         (Valid
          ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
          (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
         ;; def=Pulse.Lib.Swap.Spec.fst(488,4-488,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
         (<
          (BoxInt_proj_0 @x3)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
         ;; def=Pulse.Lib.Swap.Spec.fst(489,4-489,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
         (<
          (BoxInt_proj_0 @x4)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
         ;; def=Pulse.Lib.Swap.Spec.fst(490,4-490,14); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
         (<
          (BoxInt_proj_0 @x5)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
         ;; def=Pulse.Lib.Swap.Spec.fst(491,4-491,14); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
         (<
          (BoxInt_proj_0 @x6)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))))
        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
        (and
         (implies
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(492,19-492,20)
          (or
           label_1
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 Prims.nat)
             ;; def=Pulse.Lib.Swap.Spec.fst(192,3-478,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
             (= @x0 @x7))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0))
                ;; def=Pulse.Lib.Swap.Spec.fst(180,3-492,23); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x8))
               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
               (and
                ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(492,27-492,29)
                (or
                 label_2
                 ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                 (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0)))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 Prims.nat)
                    ;; def=Pulse.Lib.Swap.Spec.fst(182,3-481,5); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                    (= @x3 @x9))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
                       ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                       (=
                        (Pulse.Lib.Swap.Spec.iter_fun
                         U_zero
                         (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                         (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                         @x5
                         @x3)
                        @x10))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                      (and
                       (implies
                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(492,48-492,49)
                        (or
                         label_3
                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType @x11 Prims.nat)
                           ;; def=Pulse.Lib.Swap.Spec.fst(192,3-478,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                           (= @x0 @x11))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType @x12 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0))
                              ;; def=Pulse.Lib.Swap.Spec.fst(180,3-492,52); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                              (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x12))
                             ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(492,56-492,58)
                             (or
                              label_4
                              ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                              (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x0))))
                            :qid @query.6)))
                         :qid @query.5))))
                     :qid @query.4)))
                  :qid @query.3))))
              :qid @query.2)))
           :qid @query.1))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (=
            (Prims.l_and
             (Prims.l_and
              (Prims.l_and
               (Prims.l_and
                (Prims.l_and
                 (Prims.l_and
                  (Prims.l_and
                   (Prims.b2t (Prims.op_GreaterThan @x0 (BoxInt 0)))
                   (Prims.b2t (Prims.op_GreaterThan @x1 (BoxInt 0))))
                  (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
                 (Prims.b2t
                  (Prims.op_LessThan @x3 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))))
                (Prims.b2t
                 (Prims.op_LessThan @x4 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))))
               (Prims.b2t
                (Prims.op_LessThan @x5 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))))
              (Prims.b2t
               (Prims.op_LessThan @x6 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))))
             (Prims.eq2
              U_zero
              (Pulse.Lib.Swap.Spec.nat_up_to @x0)
              (Pulse.Lib.Swap.Spec.iter_fun
               U_zero
               (Pulse.Lib.Swap.Spec.nat_up_to @x0)
               (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
               @x5
               @x3)
              (Pulse.Lib.Swap.Spec.iter_fun
               U_zero
               (Pulse.Lib.Swap.Spec.nat_up_to @x0)
               (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
               @x6
               @x4)))
            @x7)
           ;; def=Pulse.Lib.Swap.Spec.fst(485,4-485,9); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Pulse.Lib.Swap.Spec.fst(486,4-486,9); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (Valid
            ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
            (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
           ;; def=Pulse.Lib.Swap.Spec.fst(488,4-488,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (<
            (BoxInt_proj_0 @x3)
            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
           ;; def=Pulse.Lib.Swap.Spec.fst(489,4-489,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (<
            (BoxInt_proj_0 @x4)
            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
           ;; def=Pulse.Lib.Swap.Spec.fst(490,4-490,14); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (<
            (BoxInt_proj_0 @x5)
            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
           ;; def=Pulse.Lib.Swap.Spec.fst(491,4-491,14); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (<
            (BoxInt_proj_0 @x6)
            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(492,19-492,20)
            (or
             label_5
             ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 Prims.nat)
               ;; def=Pulse.Lib.Swap.Spec.fst(192,3-478,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
               (= @x0 @x8))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0))
                  ;; def=Pulse.Lib.Swap.Spec.fst(180,3-492,23); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                  (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x9))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                 (and
                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(492,27-492,29)
                  (or
                   label_6
                   ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                   (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0)))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 Prims.nat)
                      ;; def=Pulse.Lib.Swap.Spec.fst(182,3-481,5); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                      (= @x3 @x10))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
                         ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                         (=
                          (Pulse.Lib.Swap.Spec.iter_fun
                           U_zero
                           (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                           @x5
                           @x3)
                          @x11))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                        (and
                         (implies
                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                          ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(492,48-492,49)
                          (or
                           label_7
                           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 Prims.nat)
                             ;; def=Pulse.Lib.Swap.Spec.fst(192,3-478,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                             (= @x0 @x12))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0))
                                ;; def=Pulse.Lib.Swap.Spec.fst(180,3-492,52); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x13))
                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(492,56-492,58)
                               (or
                                label_8
                                ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x0))))
                              :qid @query.13)))
                           :qid @query.12))))
                       :qid @query.11)))
                    :qid @query.10))))
                :qid @query.9)))
             :qid @query.8))))
         :qid @query.7))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Swap.Spec.fst(485,4-485,9); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Pulse.Lib.Swap.Spec.fst(486,4-486,9); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (Valid
            ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
            (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
           ;; def=Pulse.Lib.Swap.Spec.fst(488,4-488,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (<
            (BoxInt_proj_0 @x3)
            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
           ;; def=Pulse.Lib.Swap.Spec.fst(489,4-489,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (<
            (BoxInt_proj_0 @x4)
            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
           ;; def=Pulse.Lib.Swap.Spec.fst(490,4-490,14); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (<
            (BoxInt_proj_0 @x5)
            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
           ;; def=Pulse.Lib.Swap.Spec.fst(491,4-491,14); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (<
            (BoxInt_proj_0 @x6)
            (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
           ;; def=Pulse.Lib.Swap.Spec.fst(492,4-492,58); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (=
            (Pulse.Lib.Swap.Spec.iter_fun
             U_zero
             (Pulse.Lib.Swap.Spec.nat_up_to @x0)
             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
             @x5
             @x3)
            (Pulse.Lib.Swap.Spec.iter_fun
             U_zero
             (Pulse.Lib.Swap.Spec.nat_up_to @x0)
             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
             @x6
             @x4))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (forall ((@x8 Term))
            (! (implies
              (and
               (or label_9 (HasType @x8 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(495,4-495,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
               (or
                label_10
                ;; def=Pulse.Lib.Swap.Spec.fst(495,4-495,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                (= @x3 @x4))
               ;; def=Pulse.Lib.Swap.Spec.fst(496,4-496,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
               (or
                label_11
                ;; def=Pulse.Lib.Swap.Spec.fst(496,4-496,12); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                (= @x5 @x6)))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                (ApplyTT @x7 @x8)))
             :qid @query.15)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(499,18-499,19)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(499,18-499,19)
            (or
             label_12
             ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(499,18-499,19)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 Prims.nat)
               ;; def=Pulse.Lib.Swap.Spec.fst(221,3-478,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
               (= @x0 @x8))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
              (and
               ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(499,22-499,23)
               (or
                label_13
                ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(499,22-499,23)
                (Valid
                 ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(499,22-499,23)
                 (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2)))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 Pulse.Lib.Swap.Spec.bezout_t)
                   ;; def=Pulse.Lib.Swap.Spec.fst(223,3-480,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                   (= @x2 @x9))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                  (and
                   ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(499,24-499,26)
                   (or
                    label_14
                    ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(499,24-499,26)
                    (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0)))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 Prims.nat)
                       ;; def=Pulse.Lib.Swap.Spec.fst(224,3-481,5); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                       (= @x3 @x10))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(499,2-499,17)
                      (forall ((@x11 Term))
                       (! (implies
                         (and
                          (HasType @x11 Prims.unit)
                          ;; def=Pulse.Lib.Swap.Spec.fst(227,11-227,68); use=Pulse.Lib.Swap.Spec.fst(499,2-499,17)
                          (=
                           (Prims.op_Modulus
                            (Pulse.Lib.Swap.Spec.iter_fun
                             U_zero
                             (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                             @x5
                             @x3)
                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))
                           (Prims.op_Modulus
                            @x3
                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                         (and
                          (implies
                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(500,18-500,19)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(500,18-500,19)
                           (or
                            label_15
                            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(500,18-500,19)
                            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType @x12 Prims.nat)
                              ;; def=Pulse.Lib.Swap.Spec.fst(221,3-478,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                              (= @x0 @x12))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                             (and
                              ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(500,22-500,23)
                              (or
                               label_16
                               ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(500,22-500,23)
                               (Valid
                                ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(500,22-500,23)
                                (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2)))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                              (forall ((@x13 Term))
                               (! (implies
                                 (and
                                  (HasType @x13 Pulse.Lib.Swap.Spec.bezout_t)
                                  ;; def=Pulse.Lib.Swap.Spec.fst(223,3-480,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                  (= @x2 @x13))
                                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                 (and
                                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(500,24-500,26)
                                  (or
                                   label_17
                                   ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(500,24-500,26)
                                   (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x0)))
                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType @x14 Prims.nat)
                                      ;; def=Pulse.Lib.Swap.Spec.fst(224,3-481,8); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                      (= @x4 @x14))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(500,2-500,17)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 Prims.unit)
                                         ;; def=Pulse.Lib.Swap.Spec.fst(227,11-227,68); use=Pulse.Lib.Swap.Spec.fst(500,2-500,17)
                                         (=
                                          (Prims.op_Modulus
                                           (Pulse.Lib.Swap.Spec.iter_fun
                                            U_zero
                                            (Pulse.Lib.Swap.Spec.nat_up_to @x0)
                                            (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
                                            @x6
                                            @x4)
                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))
                                          (Prims.op_Modulus
                                           @x4
                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                        (forall ((@x16 Term))
                                         (! (implies
                                           (and
                                            (HasType @x16 Prims.pos)
                                            ;; def=FStar.Math.Lemmas.fsti(187,23-187,24); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                            (=
                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
                                             @x16))
                                           ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(501,2-501,11)
                                           (and
                                            ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(501,2-501,11)
                                            (or
                                             label_18
                                             ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(501,2-501,11)
                                             (<
                                              (BoxInt_proj_0 @x3)
                                              (BoxInt_proj_0
                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))))
                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(501,2-501,11)
                                            (forall ((@x17 Term))
                                             (! (implies
                                               (and
                                                (HasType @x17 Prims.unit)
                                                ;; def=FStar.Math.Lemmas.fsti(187,64-187,74); use=Pulse.Lib.Swap.Spec.fst(501,2-501,11)
                                                (=
                                                 (Prims.op_Modulus
                                                  @x3
                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                   @x2))
                                                 @x3))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                               (forall ((@x18 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x18 Prims.pos)
                                                   ;; def=FStar.Math.Lemmas.fsti(187,23-187,24); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                   (=
                                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                     @x2)
                                                    @x18))
                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(502,2-502,11)
                                                  (and
                                                   ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(502,2-502,11)
                                                   (or
                                                    label_19
                                                    ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(502,2-502,11)
                                                    (<
                                                     (BoxInt_proj_0 @x4)
                                                     (BoxInt_proj_0
                                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                       @x2))))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(502,2-502,11)
                                                   (forall ((@x19 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x19 Prims.unit)
                                                       ;; def=FStar.Math.Lemmas.fsti(187,64-187,74); use=Pulse.Lib.Swap.Spec.fst(502,2-502,11)
                                                       (=
                                                        (Prims.op_Modulus
                                                         @x4
                                                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d
                                                          @x2))
                                                        @x4))
                                                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                      (and
                                                       (implies
                                                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(503,27-503,28)
                                                        (>=
                                                         (BoxInt_proj_0 @x0)
                                                         (BoxInt_proj_0 (BoxInt 0)))
                                                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(503,27-503,28)
                                                        (or
                                                         label_20
                                                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(503,27-503,28)
                                                         (>
                                                          (BoxInt_proj_0 @x0)
                                                          (BoxInt_proj_0 (BoxInt 0)))))
                                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                       (forall ((@x20 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x20 Prims.nat)
                                                           ;; def=Pulse.Lib.Swap.Spec.fst(457,3-478,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                           (= @x0 @x20))
                                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                          (and
                                                           (implies
                                                            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(503,29-503,30)
                                                            (>=
                                                             (BoxInt_proj_0 @x1)
                                                             (BoxInt_proj_0 (BoxInt 0)))
                                                            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(503,29-503,30)
                                                            (or
                                                             label_21
                                                             ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(503,29-503,30)
                                                             (>
                                                              (BoxInt_proj_0 @x1)
                                                              (BoxInt_proj_0 (BoxInt 0)))))
                                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                           (forall ((@x21 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x21 Prims.nat)
                                                               ;; def=Pulse.Lib.Swap.Spec.fst(458,3-479,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                               (= @x1 @x21))
                                                              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                              (and
                                                               ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(503,31-503,32)
                                                               (or
                                                                label_22
                                                                ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(503,31-503,32)
                                                                (Valid
                                                                 ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(503,31-503,32)
                                                                 (Pulse.Lib.Swap.Spec.bezout_prop
                                                                  @x0
                                                                  @x1
                                                                  @x2)))
                                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                               (forall ((@x22 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x22
                                                                    Pulse.Lib.Swap.Spec.bezout_t)
                                                                   ;; def=Pulse.Lib.Swap.Spec.fst(459,3-480,4); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                   (= @x2 @x22))
                                                                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                  (and
                                                                   ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(503,33-503,35)
                                                                   (or
                                                                    label_23
                                                                    ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(503,33-503,35)
                                                                    (<
                                                                     (BoxInt_proj_0 @x3)
                                                                     (BoxInt_proj_0 @x0)))
                                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                   (forall ((@x23 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x23 Prims.nat)
                                                                       ;; def=Pulse.Lib.Swap.Spec.fst(460,3-481,5); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                       (= @x3 @x23))
                                                                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(503,2-503,26)
                                                                      (and
                                                                       ;; def=Pulse.Lib.Swap.Spec.fst(463,12-465,3); use=Pulse.Lib.Swap.Spec.fst(503,2-503,26)
                                                                       (or
                                                                        label_24
                                                                        ;; def=Pulse.Lib.Swap.Spec.fst(463,12-465,3); use=Pulse.Lib.Swap.Spec.fst(503,2-503,26)
                                                                        (=
                                                                         (Pulse.Lib.Swap.Spec.iter_fun
                                                                          U_zero
                                                                          (Pulse.Lib.Swap.Spec.nat_up_to
                                                                           @x0)
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            Pulse.Lib.Swap.Spec.jump@tok
                                                                            @x0)
                                                                           @x1)
                                                                          @x5
                                                                          @x3)
                                                                         (Pulse.Lib.Swap.Spec.iter_fun
                                                                          U_zero
                                                                          (Pulse.Lib.Swap.Spec.nat_up_to
                                                                           @x0)
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            Pulse.Lib.Swap.Spec.jump@tok
                                                                            @x0)
                                                                           @x1)
                                                                          @x6
                                                                          @x3)))
                                                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(503,2-503,26)
                                                                       (forall ((@x24 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x24 Prims.unit)
                                                                           ;; def=Pulse.Lib.Swap.Spec.fst(467,4-467,13); use=Pulse.Lib.Swap.Spec.fst(503,2-503,26)
                                                                           (>
                                                                            (BoxInt_proj_0
                                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                              @x2))
                                                                            (BoxInt_proj_0
                                                                             (BoxInt 0)))
                                                                           ;; def=Pulse.Lib.Swap.Spec.fst(468,4-468,28); use=Pulse.Lib.Swap.Spec.fst(503,2-503,26)
                                                                           (=
                                                                            (Prims.op_Modulus
                                                                             @x5
                                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                              @x2))
                                                                            (Prims.op_Modulus
                                                                             @x6
                                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                              @x2))))
                                                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                          (forall ((@x25 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x25
                                                                               Prims.nat)
                                                                              ;; def=FStar.Math.Lemmas.fsti(187,25-187,28); use=Pulse.Lib.Swap.Spec.fst(504,2-504,20)
                                                                              (=
                                                                               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                @x2)
                                                                               @x25))
                                                                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                             (and
                                                                              (implies
                                                                               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(504,15-504,20)
                                                                               (>=
                                                                                (BoxInt_proj_0
                                                                                 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                  @x2))
                                                                                (BoxInt_proj_0
                                                                                 (BoxInt 0)))
                                                                               ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(504,15-504,20)
                                                                               (or
                                                                                label_25
                                                                                ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(504,15-504,20)
                                                                                (>
                                                                                 (BoxInt_proj_0
                                                                                  (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                   @x2))
                                                                                 (BoxInt_proj_0
                                                                                  (BoxInt 0)))))
                                                                              ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                              (forall ((@x26 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x26
                                                                                   Prims.pos)
                                                                                  ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                                  (=
                                                                                   @x26
                                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                    @x2))
                                                                                  ;; def=FStar.Math.Lemmas.fsti(187,23-187,24); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                                  (=
                                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                    @x2)
                                                                                   @x26))
                                                                                 ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(504,2-504,11)
                                                                                 (and
                                                                                  ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(504,2-504,11)
                                                                                  (or
                                                                                   label_26
                                                                                   ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(504,2-504,11)
                                                                                   (<
                                                                                    (BoxInt_proj_0
                                                                                     @x5)
                                                                                    (BoxInt_proj_0
                                                                                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                      @x2))))
                                                                                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(504,2-504,11)
                                                                                  (forall
                                                                                    ((@x27 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x27
                                                                                       Prims.unit)
                                                                                      ;; def=FStar.Math.Lemmas.fsti(187,64-187,74); use=Pulse.Lib.Swap.Spec.fst(504,2-504,11)
                                                                                      (=
                                                                                       (Prims.op_Modulus
                                                                                        @x5
                                                                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                         @x2))
                                                                                       @x5))
                                                                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                                     (forall
                                                                                       ((@x28 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x28
                                                                                          Prims.nat)
                                                                                         ;; def=FStar.Math.Lemmas.fsti(187,25-187,28); use=Pulse.Lib.Swap.Spec.fst(505,2-505,20)
                                                                                         (=
                                                                                          (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                           @x2)
                                                                                          @x28))
                                                                                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                                        (and
                                                                                         (implies
                                                                                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(505,15-505,20)
                                                                                          (>=
                                                                                           (BoxInt_proj_0
                                                                                            (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                             @x2))
                                                                                           (BoxInt_proj_0
                                                                                            (BoxInt
                                                                                             0)))
                                                                                          ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(505,15-505,20)
                                                                                          (or
                                                                                           label_27
                                                                                           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(505,15-505,20)
                                                                                           (>
                                                                                            (BoxInt_proj_0
                                                                                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                              @x2))
                                                                                            (BoxInt_proj_0
                                                                                             (BoxInt
                                                                                              0)))))
                                                                                         ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                                         (forall
                                                                                           ((@x29
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x29
                                                                                              Prims.pos)
                                                                                             ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                                             (=
                                                                                              @x29
                                                                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                               @x2))
                                                                                             ;; def=FStar.Math.Lemmas.fsti(187,23-187,24); use=Pulse.Lib.Swap.Spec.fst(499,2-505,20)
                                                                                             (=
                                                                                              (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                               @x2)
                                                                                              @x29))
                                                                                            ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(505,2-505,11)
                                                                                            (and
                                                                                             ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(505,2-505,11)
                                                                                             (or
                                                                                              label_28
                                                                                              ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=Pulse.Lib.Swap.Spec.fst(505,2-505,11)
                                                                                              (<
                                                                                               (BoxInt_proj_0
                                                                                                @x6)
                                                                                               (BoxInt_proj_0
                                                                                                (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                                 @x2))))
                                                                                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(505,2-505,11)
                                                                                             (forall
                                                                                               ((@x30
                                                                                                 Term))
                                                                                              (! (implies
                                                                                                (and
                                                                                                 (HasType
                                                                                                  @x30
                                                                                                  Prims.unit)
                                                                                                 ;; def=FStar.Math.Lemmas.fsti(187,64-187,74); use=Pulse.Lib.Swap.Spec.fst(505,2-505,11)
                                                                                                 (=
                                                                                                  (Prims.op_Modulus
                                                                                                   @x6
                                                                                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n
                                                                                                    @x2))
                                                                                                  @x6))
                                                                                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(505,2-505,11)
                                                                                                (Valid
                                                                                                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(505,2-505,11)
                                                                                                 (ApplyTT
                                                                                                  @x7
                                                                                                  @x30)))
                                                                                               :qid
                                                                                                @query.38))))
                                                                                           :qid
                                                                                            @query.37))))
                                                                                       :qid
                                                                                        @query.36)))
                                                                                    :qid @query.35))))
                                                                                :qid @query.34))))
                                                                            :qid @query.33)))
                                                                         :qid @query.32))))
                                                                     :qid @query.31))))
                                                                 :qid @query.30))))
                                                             :qid @query.29))))
                                                         :qid @query.28))))
                                                     :qid @query.27))))
                                                 :qid @query.26)))
                                              :qid @query.25))))
                                          :qid @query.24)))
                                       :qid @query.23)))
                                    :qid @query.22))))
                                :qid @query.21))))
                            :qid @query.20))))
                        :qid @query.19)))
                     :qid @query.18))))
                 :qid @query.17))))
             :qid @query.16))))
         :qid @query.14))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_28")
(echo "label_27")
(echo "label_26")
(echo "label_25")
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

; QUERY ID: (Pulse.Lib.Swap.Spec.jump_iter_inj, 1)
; STATUS: unsat
