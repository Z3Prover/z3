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
(declare-fun FStar.Bijection.Mkbijection (Universe Universe Term Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkbijection_@0 (Term) Universe)
; Projector
(declare-fun FStar.Bijection.Mkbijection_@1 (Term) Universe)
; Projector
(declare-fun FStar.Bijection.Mkbijection_@a (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkbijection_@b (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkbijection_@left (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkbijection_@left_right (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkbijection_@right (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkbijection_@right_left (Term) Term)
(declare-fun FStar.Bijection.__proj__Mkbijection__item__left (Universe Universe Term Term Term) Term)
(declare-fun FStar.Bijection.__proj__Mkbijection__item__left@tok (Universe Universe) Term)
(declare-fun
 FStar.Bijection.__proj__Mkbijection__item__right
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Bijection.__proj__Mkbijection__item__right@tok (Universe Universe) Term)
; Constructor
(declare-fun FStar.Bijection.bijection (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Bijection.bijection@tok (Universe Universe) Term)
(declare-fun FStar.Bijection.op_Equals_Tilde (Universe Universe Term Term) Term)
(declare-fun FStar.Bijection.op_Greater_Greater (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Bijection.op_Less_Less (Universe Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.Enumerable.Mkenumerable (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Enumerable.Mkenumerable_@0 (Term) Universe)
; Projector
(declare-fun FStar.Enumerable.Mkenumerable_@_cardinal (Term) Term)
; Projector
(declare-fun FStar.Enumerable.Mkenumerable_@a (Term) Term)
; Projector
(declare-fun FStar.Enumerable.Mkenumerable_@bij (Term) Term)
(declare-fun FStar.Enumerable.__proj__Mkenumerable__item___cardinal (Universe Term Term) Term)
(declare-fun FStar.Enumerable.__proj__Mkenumerable__item__bij (Universe Term Term) Term)
(declare-fun FStar.Enumerable.cardinal (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Enumerable.enumerable (Universe Term) Term)
; token
(declare-fun FStar.Enumerable.enumerable@tok (Universe) Term)
(declare-fun FStar.Enumerable.of_nat (Universe Term Term Term) Term)
(declare-fun FStar.Enumerable.to_nat (Universe Term Term Term) Term)
(declare-fun FStar.Fin.fin (Term) Term)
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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
; projectee: bijection a b -> Prims.GTot (_: a -> Prims.GTot b)
(declare-fun Tm_arrow_060ca3b8637c2d96c521210b38e0612a (Universe Universe) Term)
; projectee: bijection a b -> Prims.GTot (_: b -> Prims.GTot a)
(declare-fun Tm_arrow_1be4c7045871ee049c09a677875e1d62 (Universe Universe) Term)
; x: a -> Prims.squash (left (right x) == x)
(declare-fun Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 (Term Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a828023d3a7e4668dd6296b4c3d57fed (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_eaaf716b226d372cea862801f854423f (Universe Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Bijection.Mkbijection ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 158)
  (=
   __@x0
   (FStar.Bijection.Mkbijection
    (FStar.Bijection.Mkbijection_@0 __@x0)
    (FStar.Bijection.Mkbijection_@1 __@x0)
    (FStar.Bijection.Mkbijection_@a __@x0)
    (FStar.Bijection.Mkbijection_@b __@x0)
    (FStar.Bijection.Mkbijection_@right __@x0)
    (FStar.Bijection.Mkbijection_@left __@x0)
    (FStar.Bijection.Mkbijection_@left_right __@x0)
    (FStar.Bijection.Mkbijection_@right_left __@x0)))))
; Discriminator definition
(define-fun is-FStar.Enumerable.Mkenumerable ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (=
   __@x0
   (FStar.Enumerable.Mkenumerable
    (FStar.Enumerable.Mkenumerable_@0 __@x0)
    (FStar.Enumerable.Mkenumerable_@a __@x0)
    (FStar.Enumerable.Mkenumerable_@_cardinal __@x0)
    (FStar.Enumerable.Mkenumerable_@bij __@x0)))))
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
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_either; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_073fa755d4b6c313ef308275c3dcff5f))
  :named @kick_partial_app_073fa755d4b6c313ef308275c3dcff5f))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_either; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_0cf4102e83696e9a37d4f46e21348c73))
  :named @kick_partial_app_0cf4102e83696e9a37d4f46e21348c73))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.op_Greater_Greater; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_13b62c593a5cace42ddf9f91fda97fff))
  :named @kick_partial_app_13b62c593a5cace42ddf9f91fda97fff))
; kick_partial_app
;;; Fact-ids: Name FStar.Enumerable.of_nat; Namespace FStar.Enumerable
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_23eac7a7def7ab3f2944538c234d2c11))
  :named @kick_partial_app_23eac7a7def7ab3f2944538c234d2c11))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_29f4033e7df43188c61d8f741893f757))
  :named @kick_partial_app_29f4033e7df43188c61d8f741893f757))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_erase; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_39f935255f9fda3aaa91e409d95b3e8d))
  :named @kick_partial_app_39f935255f9fda3aaa91e409d95b3e8d))
; kick_partial_app
;;; Fact-ids: Name FStar.Enumerable.to_nat; Namespace FStar.Enumerable
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_3b7e7b713c128a39bac7c9d1e7cd51e2))
  :named @kick_partial_app_3b7e7b713c128a39bac7c9d1e7cd51e2))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.inv_lemma_pat; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_4316ab8ecde6abd792ec6df072a97de7))
  :named @kick_partial_app_4316ab8ecde6abd792ec6df072a97de7))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_445d9b8ef5247fc3e6b75903fb42aea6))
  :named @kick_partial_app_445d9b8ef5247fc3e6b75903fb42aea6))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_5f2aef756e3632cf3ef25e1412a4ac5f))
  :named @kick_partial_app_5f2aef756e3632cf3ef25e1412a4ac5f))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.inj_bij'; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_69fd3e1c1f664907e723c58030a0ab9c))
  :named @kick_partial_app_69fd3e1c1f664907e723c58030a0ab9c))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_6b5463c054fe722a38881b638af8b715))
  :named @kick_partial_app_6b5463c054fe722a38881b638af8b715))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_either; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_6c26f8e0dfe6fd8363f5cd006e4bc913))
  :named @kick_partial_app_6c26f8e0dfe6fd8363f5cd006e4bc913))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_742309c605f0faf0616f9314c9730a46))
  :named @kick_partial_app_742309c605f0faf0616f9314c9730a46))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_inv_fwd; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_76890e74e0eaa9a11d4de0ca59c45f48))
  :named @kick_partial_app_76890e74e0eaa9a11d4de0ca59c45f48))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.op_Less_Less; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_88ace8e4b90cd42ee1719bd8f44dd1da))
  :named @kick_partial_app_88ace8e4b90cd42ee1719bd8f44dd1da))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_900a16f4cce308e5ac3f1943e60801d1))
  :named @kick_partial_app_900a16f4cce308e5ac3f1943e60801d1))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_a347e84707d5e0563a0b2f8fc9608d61))
  :named @kick_partial_app_a347e84707d5e0563a0b2f8fc9608d61))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_erase; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_afce528130b6ecaea50d9fa42cf9c6e9))
  :named @kick_partial_app_afce528130b6ecaea50d9fa42cf9c6e9))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.inv_lemma_pat; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_b7277bd0436ecf161112fa9b1b21db63))
  :named @kick_partial_app_b7277bd0436ecf161112fa9b1b21db63))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_b85e73222f3b0e2b7de6e03cf8b7a63e))
  :named @kick_partial_app_b85e73222f3b0e2b7de6e03cf8b7a63e))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_inv_fwd; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_e199b1e847d7621ede35884e219f200e))
  :named @kick_partial_app_e199b1e847d7621ede35884e219f200e))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_either; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_e4396345f94cee79d1437121532df99f))
  :named @kick_partial_app_e4396345f94cee79d1437121532df99f))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_fb6ee1892ff4f0c168cd2cd494e7e9cf))
  :named @kick_partial_app_fb6ee1892ff4f0c168cd2cd494e7e9cf))
; interpretation_Tm_arrow_060ca3b8637c2d96c521210b38e0612a
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_060ca3b8637c2d96c521210b38e0612a @u1 @u2))
     (and
      ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Bijection.bijection @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u1 @u2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_060ca3b8637c2d96c521210b38e0612a.1))
      (IsTotFun @x0)
      ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_060ca3b8637c2d96c521210b38e0612a.2))
      ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Bijection_interpretation_Tm_arrow_060ca3b8637c2d96c521210b38e0612a.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_060ca3b8637c2d96c521210b38e0612a @u1 @u2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_060ca3b8637c2d96c521210b38e0612a))
  :named FStar.Bijection_interpretation_Tm_arrow_060ca3b8637c2d96c521210b38e0612a))
; interpretation_Tm_arrow_1be4c7045871ee049c09a677875e1d62
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1be4c7045871ee049c09a677875e1d62 @u1 @u2))
     (and
      ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Bijection.bijection @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x3 @u2 @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_1be4c7045871ee049c09a677875e1d62.1))
      (IsTotFun @x0)
      ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_1be4c7045871ee049c09a677875e1d62.2))
      ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Bijection_interpretation_Tm_arrow_1be4c7045871ee049c09a677875e1d62.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1be4c7045871ee049c09a677875e1d62 @u1 @u2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_1be4c7045871ee049c09a677875e1d62))
  :named FStar.Bijection_interpretation_Tm_arrow_1be4c7045871ee049c09a677875e1d62))
; interpretation_Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,16-25,50); use=FStar.Bijection.fsti(25,17-25,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Bijection.fsti(16,16-25,50); use=FStar.Bijection.fsti(25,17-25,50)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_eaaf716b226d372cea862801f854423f @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x1 @u2 @x3 @x4)))
    :qid FStar.Bijection_interpretation_Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777))
  :named FStar.Bijection_interpretation_Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777))
; interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: Name FStar.List.Tot.Base.map_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4))
     ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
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
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= 158 (Term_constr_id (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.Bijection.Mkbijection))
  :named constructor_distinct_FStar.Bijection.Mkbijection))
; Constructor distinct
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 141 (Term_constr_id (FStar.Bijection.bijection @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Bijection.bijection @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Bijection.bijection))
  :named constructor_distinct_FStar.Bijection.bijection))
; Constructor distinct
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 111 (Term_constr_id (FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Enumerable.Mkenumerable))
  :named constructor_distinct_FStar.Enumerable.Mkenumerable))
; Constructor distinct
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 104 (Term_constr_id (FStar.Enumerable.enumerable @u0 @x1)))
    :pattern ((FStar.Enumerable.enumerable @u0 @x1))
    :qid constructor_distinct_FStar.Enumerable.enumerable))
  :named constructor_distinct_FStar.Enumerable.enumerable))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.Bijection.bijection @u1 @u2 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x10 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x9 @x10 @u1 @u2))
      (HasTypeFuel @u0 @x6 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x10 @x9 @u2 @u1))
      (HasTypeFuel @u0 @x7 (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x9 @u1 @x6 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x10 @u2 @x5 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.Bijection.bijection @u1 @u2 @x9 @x10)))
    :qid data_elim_FStar.Bijection.Mkbijection))
  :named data_elim_FStar.Bijection.Mkbijection))
; data constructor typing elim
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Enumerable.Mkenumerable @u1 @x2 @x3 @x4)
      (FStar.Enumerable.enumerable @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 Prims.nat)
      (HasTypeFuel @u0 @x4 (FStar.Bijection.op_Equals_Tilde @u1 U_zero @x5 (FStar.Fin.fin @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Enumerable.Mkenumerable @u1 @x2 @x3 @x4)
       (FStar.Enumerable.enumerable @u1 @x5)))
    :qid data_elim_FStar.Enumerable.Mkenumerable))
  :named data_elim_FStar.Enumerable.Mkenumerable))
; data constructor typing intro
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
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
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u1 @u2))
      (HasTypeFuel @u0 @x6 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x3 @u2 @u1))
      (HasTypeFuel @u0 @x7 (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x3 @u1 @x6 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x4 @u2 @x5 @x6)))
     (HasTypeFuel
      @u0
      (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.Bijection.bijection @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.Bijection.bijection @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Bijection.Mkbijection@tok))
  :named data_typing_intro_FStar.Bijection.Mkbijection@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 Prims.nat)
      (HasTypeFuel @u0 @x4 (FStar.Bijection.op_Equals_Tilde @u1 U_zero @x2 (FStar.Fin.fin @x3))))
     (HasTypeFuel
      @u0
      (FStar.Enumerable.Mkenumerable @u1 @x2 @x3 @x4)
      (FStar.Enumerable.enumerable @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Enumerable.Mkenumerable @u1 @x2 @x3 @x4)
       (FStar.Enumerable.enumerable @u1 @x2)))
    :qid data_typing_intro_FStar.Enumerable.Mkenumerable@tok))
  :named data_typing_intro_FStar.Enumerable.Mkenumerable@tok))
; Equation for FStar.Bijection.op_Equals_Tilde
;;; Fact-ids: Name FStar.Bijection.op_Equals_Tilde; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(30,6-30,8); use=FStar.Bijection.fsti(30,6-30,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3)
     (FStar.Bijection.bijection @u0 @u1 @x2 @x3))
    :pattern ((FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3))
    :qid equation_FStar.Bijection.op_Equals_Tilde))
  :named equation_FStar.Bijection.op_Equals_Tilde))
; Equation for FStar.Bijection.op_Greater_Greater
;;; Fact-ids: Name FStar.Bijection.op_Greater_Greater; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(51,7-51,8); use=FStar.Bijection.fsti(51,7-51,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Bijection.op_Greater_Greater @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
       @x5)
      @x4))
    :pattern ((FStar.Bijection.op_Greater_Greater @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Bijection.op_Greater_Greater))
  :named equation_FStar.Bijection.op_Greater_Greater))
; Equation for FStar.Bijection.op_Less_Less
;;; Fact-ids: Name FStar.Bijection.op_Less_Less; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(52,6-52,8); use=FStar.Bijection.fsti(52,6-52,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Bijection.op_Less_Less @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
       @x5)
      @x4))
    :pattern ((FStar.Bijection.op_Less_Less @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Bijection.op_Less_Less))
  :named equation_FStar.Bijection.op_Less_Less))
; Equation for FStar.Enumerable.cardinal
;;; Fact-ids: Name FStar.Enumerable.cardinal; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(15,4-15,12); use=FStar.Enumerable.fsti(15,4-15,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Enumerable.cardinal @u0 @x1 @x2)
     (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u0 @x1 @x2))
    :pattern ((FStar.Enumerable.cardinal @u0 @x1 @x2))
    :qid equation_FStar.Enumerable.cardinal))
  :named equation_FStar.Enumerable.cardinal))
; Equation for FStar.Enumerable.of_nat
;;; Fact-ids: Name FStar.Enumerable.of_nat; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(20,4-20,10); use=FStar.Enumerable.fsti(20,4-20,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Enumerable.of_nat @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 U_zero) @x1)
        (FStar.Fin.fin (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u0 @x1 @x2)))
       (FStar.Enumerable.__proj__Mkenumerable__item__bij @u0 @x1 @x2))
      @x3))
    :pattern ((FStar.Enumerable.of_nat @u0 @x1 @x2 @x3))
    :qid equation_FStar.Enumerable.of_nat))
  :named equation_FStar.Enumerable.of_nat))
; Equation for FStar.Enumerable.to_nat
;;; Fact-ids: Name FStar.Enumerable.to_nat; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(17,4-17,10); use=FStar.Enumerable.fsti(17,4-17,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Enumerable.to_nat @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 U_zero) @x1)
        (FStar.Fin.fin (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u0 @x1 @x2)))
       (FStar.Enumerable.__proj__Mkenumerable__item__bij @u0 @x1 @x2))
      @x3))
    :pattern ((FStar.Enumerable.to_nat @u0 @x1 @x2 @x3))
    :qid equation_FStar.Enumerable.to_nat))
  :named equation_FStar.Enumerable.to_nat))
; Equation for FStar.Fin.fin
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,4-40,7); use=FStar.Fin.fsti(40,4-40,7)
  (forall ((@x0 Term))
   (! (= (FStar.Fin.fin @x0) (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0))
    :pattern ((FStar.Fin.fin @x0))
    :qid equation_FStar.Fin.fin))
  :named equation_FStar.Fin.fin))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; fresh token
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 142 (Term_constr_id (FStar.Bijection.bijection@tok @u0 @u1)))
    :pattern ((FStar.Bijection.bijection@tok @u0 @u1))
    :qid fresh_token_FStar.Bijection.bijection@tok))
  :named fresh_token_FStar.Bijection.bijection@tok))
; fresh token
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! (forall ((@u0 Universe))
   (! (= 105 (Term_constr_id (FStar.Enumerable.enumerable@tok @u0)))
    :pattern ((FStar.Enumerable.enumerable@tok @u0))
    :qid fresh_token_FStar.Enumerable.enumerable@tok))
  :named fresh_token_FStar.Enumerable.enumerable@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Bijection.bijection @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Bijection.Mkbijection @x1)
      (= @u2 (FStar.Bijection.Mkbijection_@0 @x1))
      (= @u3 (FStar.Bijection.Mkbijection_@1 @x1))
      (= @x4 (FStar.Bijection.Mkbijection_@a @x1))
      (= @x5 (FStar.Bijection.Mkbijection_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Bijection.bijection @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Bijection.bijection))
  :named fuel_guarded_inversion_FStar.Bijection.bijection))
; inversion axiom
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Enumerable.enumerable @u2 @x3))
     (and
      (is-FStar.Enumerable.Mkenumerable @x1)
      (= @u2 (FStar.Enumerable.Mkenumerable_@0 @x1))
      (= @x3 (FStar.Enumerable.Mkenumerable_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Enumerable.enumerable @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Enumerable.enumerable))
  :named fuel_guarded_inversion_FStar.Enumerable.enumerable))
; function token typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(20,2-20,6); use=FStar.Bijection.fsti(20,2-20,6)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1)
     (Tm_arrow_1be4c7045871ee049c09a677875e1d62 @u0 @u1))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1))
    :qid function_token_typing_FStar.Bijection.__proj__Mkbijection__item__left))
  :named function_token_typing_FStar.Bijection.__proj__Mkbijection__item__left))
; function token typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(19,2-19,7); use=FStar.Bijection.fsti(19,2-19,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1)
     (Tm_arrow_060ca3b8637c2d96c521210b38e0612a @u0 @u1))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1))
    :qid function_token_typing_FStar.Bijection.__proj__Mkbijection__item__right))
  :named function_token_typing_FStar.Bijection.__proj__Mkbijection__item__right))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_a828023d3a7e4668dd6296b4c3d57fed
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0))))
    :qid haseqTm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named haseqTm_refine_a828023d3a7e4668dd6296b4c3d57fed))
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
; haseq for Tm_refine_eaaf716b226d372cea862801f854423f
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(25,29-25,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_eaaf716b226d372cea862801f854423f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_eaaf716b226d372cea862801f854423f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_eaaf716b226d372cea862801f854423f))
  :named haseqTm_refine_eaaf716b226d372cea862801f854423f))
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
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! (and
   ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Bijection.bijection@tok @u0 @u1))
     :pattern ((FStar.Bijection.bijection@tok @u0 @u1))
     :qid kinding_FStar.Bijection.bijection@tok))
   ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Bijection.bijection@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Bijection.bijection@tok @u0 @u1) @x2))
     :qid kinding_FStar.Bijection.bijection@tok.1))
   ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Bijection.bijection @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Bijection.bijection @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Bijection.bijection@tok.2)))
  :named kinding_FStar.Bijection.bijection@tok))
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! (and
   ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Enumerable.enumerable@tok @u0))
     :pattern ((FStar.Enumerable.enumerable@tok @u0))
     :qid kinding_FStar.Enumerable.enumerable@tok))
   ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Enumerable.enumerable @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Enumerable.enumerable @u0 @x1))
     :qid kinding_FStar.Enumerable.enumerable@tok.1)))
  :named kinding_FStar.Enumerable.enumerable@tok))
; kinding_Tm_arrow_060ca3b8637c2d96c521210b38e0612a
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_060ca3b8637c2d96c521210b38e0612a @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_060ca3b8637c2d96c521210b38e0612a @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_060ca3b8637c2d96c521210b38e0612a))
  :named kinding_Tm_arrow_060ca3b8637c2d96c521210b38e0612a))
; kinding_Tm_arrow_1be4c7045871ee049c09a677875e1d62
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,26); use=FStar.Bijection.fsti(16,5-16,26)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_1be4c7045871ee049c09a677875e1d62 @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_1be4c7045871ee049c09a677875e1d62 @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_1be4c7045871ee049c09a677875e1d62))
  :named kinding_Tm_arrow_1be4c7045871ee049c09a677875e1d62))
; kinding_Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,16-25,50); use=FStar.Bijection.fsti(25,17-25,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777))
  :named kinding_Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: Name FStar.List.Tot.Base.map_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; Lemma: FStar.Bijection.bij_inv_bk
;;; Fact-ids: Name FStar.Bijection.bij_inv_bk; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3))
      (HasType @x5 @x3))
     ;; def=FStar.Bijection.fsti(37,10-37,35); use=FStar.Bijection.fsti(37,10-37,35)
     (=
      @x5
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
        @x4)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
         @x4)
        @x5))))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
        @x4)
       @x5))
    :qid lemma_FStar.Bijection.bij_inv_bk))
  :named lemma_FStar.Bijection.bij_inv_bk))
; Lemma: FStar.Bijection.bij_inv_fwd
;;; Fact-ids: Name FStar.Bijection.bij_inv_fwd; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3))
      (HasType @x5 @x2))
     ;; def=FStar.Bijection.fsti(33,10-33,35); use=FStar.Bijection.fsti(33,10-33,35)
     (=
      @x5
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
        @x4)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
         @x4)
        @x5))))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
        @x4)
       @x5))
    :qid lemma_FStar.Bijection.bij_inv_fwd))
  :named lemma_FStar.Bijection.bij_inv_fwd))
; Lemma: FStar.Bijection.inv_lemma_pat
;;; Fact-ids: Name FStar.Bijection.inv_lemma_pat; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3))
      (HasType @x5 @x2)
      (HasType @x6 @x3))
     ;; def=FStar.Bijection.fsti(55,10-55,44); use=FStar.Bijection.fsti(55,10-55,44)
     (iff
      ;; def=FStar.Bijection.fsti(55,11-55,24); use=FStar.Bijection.fsti(55,11-55,24)
      (= (FStar.Bijection.op_Greater_Greater @u0 @u1 @x2 @x3 @x5 @x4) @x6)
      ;; def=FStar.Bijection.fsti(55,30-55,43); use=FStar.Bijection.fsti(55,30-55,43)
      (= @x5 (FStar.Bijection.op_Less_Less @u0 @u1 @x2 @x3 @x6 @x4))))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
        @x4)
       @x5)
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
        @x4)
       @x6))
    :qid lemma_FStar.Bijection.inv_lemma_pat))
  :named lemma_FStar.Bijection.inv_lemma_pat))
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
; Projector equation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(20,2-20,6); use=FStar.Bijection.fsti(20,2-20,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (FStar.Bijection.Mkbijection_@left @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Bijection.Mkbijection_@left))
  :named proj_equation_FStar.Bijection.Mkbijection_@left))
; Projector equation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(19,2-19,7); use=FStar.Bijection.fsti(19,2-19,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (FStar.Bijection.Mkbijection_@right @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Bijection.Mkbijection_@right))
  :named proj_equation_FStar.Bijection.Mkbijection_@right))
; Projector equation
;;; Fact-ids: Name FStar.Enumerable.__proj__Mkenumerable__item___cardinal; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(11,2-11,11); use=FStar.Enumerable.fsti(11,2-11,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u0 @x1 @x2)
     (FStar.Enumerable.Mkenumerable_@_cardinal @x2))
    :pattern ((FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u0 @x1 @x2))
    :qid proj_equation_FStar.Enumerable.Mkenumerable_@_cardinal))
  :named proj_equation_FStar.Enumerable.Mkenumerable_@_cardinal))
; Projector equation
;;; Fact-ids: Name FStar.Enumerable.__proj__Mkenumerable__item__bij; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(12,2-12,5); use=FStar.Enumerable.fsti(12,2-12,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Enumerable.__proj__Mkenumerable__item__bij @u0 @x1 @x2)
     (FStar.Enumerable.Mkenumerable_@bij @x2))
    :pattern ((FStar.Enumerable.__proj__Mkenumerable__item__bij @u0 @x1 @x2))
    :qid proj_equation_FStar.Enumerable.Mkenumerable_@bij))
  :named proj_equation_FStar.Enumerable.Mkenumerable_@bij))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Bijection.Mkbijection_@0 (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     @u0)
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.Bijection.Mkbijection_@0))
  :named projection_inverse_FStar.Bijection.Mkbijection_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Bijection.Mkbijection_@1 (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     @u1)
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.Bijection.Mkbijection_@1))
  :named projection_inverse_FStar.Bijection.Mkbijection_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Bijection.Mkbijection_@a (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x2)
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.Bijection.Mkbijection_@a))
  :named projection_inverse_FStar.Bijection.Mkbijection_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Bijection.Mkbijection_@b (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x3)
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.Bijection.Mkbijection_@b))
  :named projection_inverse_FStar.Bijection.Mkbijection_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Bijection.Mkbijection_@left
      (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x5)
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.Bijection.Mkbijection_@left))
  :named projection_inverse_FStar.Bijection.Mkbijection_@left))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Bijection.Mkbijection_@left_right
      (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x6)
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.Bijection.Mkbijection_@left_right))
  :named projection_inverse_FStar.Bijection.Mkbijection_@left_right))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Bijection.Mkbijection_@right
      (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x4)
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.Bijection.Mkbijection_@right))
  :named projection_inverse_FStar.Bijection.Mkbijection_@right))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Bijection.Mkbijection_@right_left
      (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x7)
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.Bijection.Mkbijection_@right_left))
  :named projection_inverse_FStar.Bijection.Mkbijection_@right_left))
; Projection inverse
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Enumerable.Mkenumerable_@0 (FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Enumerable.Mkenumerable_@0))
  :named projection_inverse_FStar.Enumerable.Mkenumerable_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Enumerable.Mkenumerable_@_cardinal (FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Enumerable.Mkenumerable_@_cardinal))
  :named projection_inverse_FStar.Enumerable.Mkenumerable_@_cardinal))
; Projection inverse
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Enumerable.Mkenumerable_@a (FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Enumerable.Mkenumerable_@a))
  :named projection_inverse_FStar.Enumerable.Mkenumerable_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Enumerable.Mkenumerable_@bij (FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.Enumerable.Mkenumerable @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Enumerable.Mkenumerable_@bij))
  :named projection_inverse_FStar.Enumerable.Mkenumerable_@bij))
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
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Fin.fsti(40,27-40,33)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Fin.fsti(40,37-40,42)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x2)))
    :qid refinement_interpretation_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named refinement_interpretation_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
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
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(25,29-25,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_eaaf716b226d372cea862801f854423f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(25,29-25,50)
      (= (ApplyTT @x3 (ApplyTT @x4 @x5)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_eaaf716b226d372cea862801f854423f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_eaaf716b226d372cea862801f854423f))
  :named refinement_interpretation_Tm_refine_eaaf716b226d372cea862801f854423f))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named refinement_kinding_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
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
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(25,29-25,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_eaaf716b226d372cea862801f854423f @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_eaaf716b226d372cea862801f854423f @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_eaaf716b226d372cea862801f854423f))
  :named refinement_kinding_Tm_refine_eaaf716b226d372cea862801f854423f))
; subterm ordering
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.Bijection.bijection @u1 @u2 @x9 @x10))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Bijection.Mkbijection @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.Bijection.bijection @u1 @u2 @x9 @x10)))
    :qid subterm_ordering_FStar.Bijection.Mkbijection))
  :named subterm_ordering_FStar.Bijection.Mkbijection))
; subterm ordering
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Enumerable.Mkenumerable @u1 @x2 @x3 @x4)
      (FStar.Enumerable.enumerable @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Enumerable.Mkenumerable @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Enumerable.Mkenumerable @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Enumerable.Mkenumerable @u1 @x2 @x3 @x4)
       (FStar.Enumerable.enumerable @u1 @x5)))
    :qid subterm_ordering_FStar.Enumerable.Mkenumerable))
  :named subterm_ordering_FStar.Enumerable.Mkenumerable))
; Name-token correspondence
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(20,2-20,6); use=FStar.Bijection.fsti(20,2-20,6)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Bijection.fsti(20,2-20,6); use=FStar.Bijection.fsti(20,2-20,6)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Bijection.__proj__Mkbijection__item__left.1))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1))
    :qid token_correspondence_FStar.Bijection.__proj__Mkbijection__item__left))
  :named token_correspondence_FStar.Bijection.__proj__Mkbijection__item__left))
; Name-token correspondence
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(19,2-19,7); use=FStar.Bijection.fsti(19,2-19,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Bijection.fsti(19,2-19,7); use=FStar.Bijection.fsti(19,2-19,7)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Bijection.__proj__Mkbijection__item__right.1))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1))
    :qid token_correspondence_FStar.Bijection.__proj__Mkbijection__item__right))
  :named token_correspondence_FStar.Bijection.__proj__Mkbijection__item__right))
; name-token correspondence
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Bijection.bijection@tok @u0 @u1) @x2) @x3)
     (FStar.Bijection.bijection @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Bijection.bijection@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Bijection.bijection @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Bijection.bijection@tok))
  :named token_correspondence_FStar.Bijection.bijection@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.Enumerable.enumerable; Namespace FStar.Enumerable; Name FStar.Enumerable.Mkenumerable; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(10,6-10,16); use=FStar.Enumerable.fsti(10,6-10,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Enumerable.enumerable@tok @u0) @x1) (FStar.Enumerable.enumerable @u0 @x1))
    :pattern ((ApplyTT (FStar.Enumerable.enumerable@tok @u0) @x1))
    :pattern ((FStar.Enumerable.enumerable @u0 @x1))
    :qid token_correspondence_FStar.Enumerable.enumerable@tok))
  :named token_correspondence_FStar.Enumerable.enumerable@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(20,2-20,6); use=FStar.Bijection.fsti(20,2-20,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.bijection @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
      (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x2 @u1 @u0)))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.__proj__Mkbijection__item__left))
  :named typing_FStar.Bijection.__proj__Mkbijection__item__left))
; free var typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(19,2-19,7); use=FStar.Bijection.fsti(19,2-19,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.bijection @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
      (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.__proj__Mkbijection__item__right))
  :named typing_FStar.Bijection.__proj__Mkbijection__item__right))
; free var typing
;;; Fact-ids: Name FStar.Bijection.op_Equals_Tilde; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(30,6-30,8); use=FStar.Bijection.fsti(30,6-30,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3))
    :qid typing_FStar.Bijection.op_Equals_Tilde))
  :named typing_FStar.Bijection.op_Equals_Tilde))
; free var typing
;;; Fact-ids: Name FStar.Bijection.op_Greater_Greater; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(51,7-51,8); use=FStar.Bijection.fsti(51,7-51,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 @x2)
      (HasType @x5 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3)))
     (HasType (FStar.Bijection.op_Greater_Greater @u0 @u1 @x2 @x3 @x4 @x5) @x3))
    :pattern ((FStar.Bijection.op_Greater_Greater @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Bijection.op_Greater_Greater))
  :named typing_FStar.Bijection.op_Greater_Greater))
; free var typing
;;; Fact-ids: Name FStar.Bijection.op_Less_Less; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(52,6-52,8); use=FStar.Bijection.fsti(52,6-52,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 @x3)
      (HasType @x5 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3)))
     (HasType (FStar.Bijection.op_Less_Less @u0 @u1 @x2 @x3 @x4 @x5) @x2))
    :pattern ((FStar.Bijection.op_Less_Less @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Bijection.op_Less_Less))
  :named typing_FStar.Bijection.op_Less_Less))
; free var typing
;;; Fact-ids: Name FStar.Enumerable.__proj__Mkenumerable__item___cardinal; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(11,2-11,11); use=FStar.Enumerable.fsti(11,2-11,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Enumerable.enumerable @u0 @x1)))
     (HasType (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u0 @x1 @x2))
    :qid typing_FStar.Enumerable.__proj__Mkenumerable__item___cardinal))
  :named typing_FStar.Enumerable.__proj__Mkenumerable__item___cardinal))
; free var typing
;;; Fact-ids: Name FStar.Enumerable.__proj__Mkenumerable__item__bij; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(12,2-12,5); use=FStar.Enumerable.fsti(12,2-12,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Enumerable.enumerable @u0 @x1)))
     (HasType
      (FStar.Enumerable.__proj__Mkenumerable__item__bij @u0 @x1 @x2)
      (FStar.Bijection.op_Equals_Tilde
       @u0
       U_zero
       @x1
       (FStar.Fin.fin (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u0 @x1 @x2)))))
    :pattern ((FStar.Enumerable.__proj__Mkenumerable__item__bij @u0 @x1 @x2))
    :qid typing_FStar.Enumerable.__proj__Mkenumerable__item__bij))
  :named typing_FStar.Enumerable.__proj__Mkenumerable__item__bij))
; free var typing
;;; Fact-ids: Name FStar.Enumerable.cardinal; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(15,4-15,12); use=FStar.Enumerable.fsti(15,4-15,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Enumerable.enumerable @u0 @x1)))
     (HasType (FStar.Enumerable.cardinal @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Enumerable.cardinal @u0 @x1 @x2))
    :qid typing_FStar.Enumerable.cardinal))
  :named typing_FStar.Enumerable.cardinal))
; free var typing
;;; Fact-ids: Name FStar.Enumerable.of_nat; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(20,4-20,10); use=FStar.Enumerable.fsti(20,4-20,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Enumerable.enumerable @u0 @x1))
      (HasType @x3 (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))))
     (HasType (FStar.Enumerable.of_nat @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Enumerable.of_nat @u0 @x1 @x2 @x3))
    :qid typing_FStar.Enumerable.of_nat))
  :named typing_FStar.Enumerable.of_nat))
; free var typing
;;; Fact-ids: Name FStar.Enumerable.to_nat; Namespace FStar.Enumerable
(assert
 (! ;; def=FStar.Enumerable.fsti(17,4-17,10); use=FStar.Enumerable.fsti(17,4-17,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Enumerable.enumerable @u0 @x1))
      (HasType @x3 @x1))
     (HasType
      (FStar.Enumerable.to_nat @u0 @x1 @x2 @x3)
      (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))))
    :pattern ((FStar.Enumerable.to_nat @u0 @x1 @x2 @x3))
    :qid typing_FStar.Enumerable.to_nat))
  :named typing_FStar.Enumerable.to_nat))
; free var typing
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,4-40,7); use=FStar.Fin.fsti(40,4-40,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.Fin.fin @x0) (Tm_type U_zero)))
    :pattern ((FStar.Fin.fin @x0))
    :qid typing_FStar.Fin.fin))
  :named typing_FStar.Fin.fin))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
(declare-fun uu___193 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_edc24c5d60ab080cc6f0a0a42ba2b280))
  :named @kick_partial_app_edc24c5d60ab080cc6f0a0a42ba2b280))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_edf3518ab02b443e3826a82c1a4eb29b))
  :named @kick_partial_app_edf3518ab02b443e3826a82c1a4eb29b))
(declare-fun Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Enumerable.fst(11,8-11,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb))
  :named refinement_kinding_Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Enumerable.fst(11,8-11,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Enumerable.fst(11,8-11,18)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 U_zero) @x3)
          (FStar.Fin.fin (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u2 @x3 @x4)))
         (FStar.Enumerable.__proj__Mkenumerable__item__bij @u2 @x3 @x4))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 U_zero) @x3)
           (FStar.Fin.fin (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u2 @x3 @x4)))
          (FStar.Enumerable.__proj__Mkenumerable__item__bij @u2 @x3 @x4))
         @x5))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb))
  :named refinement_interpretation_Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb))
; haseq for Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Enumerable.fst(11,8-11,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6f0d5d1e6f458eccad285fb13092a1bb))
  :named haseqTm_refine_6f0d5d1e6f458eccad285fb13092a1bb))



; Encoding query formula : forall (a: Type)
;   (d: FStar.Enumerable.enumerable a)
;   (x: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Enumerable.to_nat (FStar.Enumerable.of_nat x) == x ==> p pure_result) ==>
;     (forall (b: Prims.squash (d.bij.right (d.bij.left x) == x))
;         (any_result: Prims.squash (d.bij.right (d.bij.left x) == x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let to_of_pat’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___193))
       (HasType @x1 (FStar.Enumerable.enumerable uu___193 @x0))
       (HasType @x2 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___193 @x0 @x1))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(11,2-11,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Enumerable.fst(8,10-8,34); use=FStar.Enumerable.fst(11,2-11,20)
              (or
               label_2
               ;; def=FStar.Enumerable.fst(8,10-8,34); use=FStar.Enumerable.fst(11,2-11,20)
               (=
                (FStar.Enumerable.to_nat
                 uu___193
                 @x0
                 @x1
                 (FStar.Enumerable.of_nat uu___193 @x0 @x1 @x2))
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(11,2-11,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(11,2-11,20)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(11,2-11,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(11,2-11,20)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(11,2-11,20)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb uu___193 @x0 @x1 @x2))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(11,2-11,20)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_6f0d5d1e6f458eccad285fb13092a1bb uu___193 @x0 @x1 @x2))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(11,2-11,20)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(11,2-11,20)
                (ApplyTT @x3 @x5)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Enumerable.to_of_pat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.Enumerable.to_of_pat
;;; Fact-ids: Name FStar.Enumerable.to_of_pat; Namespace FStar.Enumerable
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Enumerable.enumerable @u0 @x1))
      (HasType @x3 (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))))
     ;; def=FStar.Enumerable.fsti(24,10-24,34); use=FStar.Enumerable.fst(7,4-7,13)
     (= (FStar.Enumerable.to_nat @u0 @x1 @x2 (FStar.Enumerable.of_nat @u0 @x1 @x2 @x3)) @x3))
    :pattern ((FStar.Enumerable.to_nat @u0 @x1 @x2 (FStar.Enumerable.of_nat @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Enumerable.to_of_pat))
  :named lemma_FStar.Enumerable.to_of_pat))
(push) ;; push{1
; universe local constant
(declare-fun uu___172 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_3f69ca65a878d3038ac1fb14025d16f9))
  :named @kick_partial_app_3f69ca65a878d3038ac1fb14025d16f9))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_4f4619229c389d6f443a5a094cd0c6d2))
  :named @kick_partial_app_4f4619229c389d6f443a5a094cd0c6d2))
(declare-fun Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Enumerable.fst(17,8-17,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06))
  :named refinement_kinding_Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Enumerable.fst(17,8-17,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Enumerable.fst(17,8-17,18)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 U_zero) @x3)
          (FStar.Fin.fin (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u2 @x3 @x4)))
         (FStar.Enumerable.__proj__Mkenumerable__item__bij @u2 @x3 @x4))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 U_zero) @x3)
           (FStar.Fin.fin (FStar.Enumerable.__proj__Mkenumerable__item___cardinal @u2 @x3 @x4)))
          (FStar.Enumerable.__proj__Mkenumerable__item__bij @u2 @x3 @x4))
         @x5))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06))
  :named refinement_interpretation_Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06))
; haseq for Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Enumerable.fst(17,8-17,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4143cacac49cd7ae5f0c8b64c56efa06))
  :named haseqTm_refine_4143cacac49cd7ae5f0c8b64c56efa06))



; Encoding query formula : forall (a: Type) (d: FStar.Enumerable.enumerable a) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Enumerable.of_nat (FStar.Enumerable.to_nat x) == x ==> p pure_result) ==>
;     (forall (b: Prims.squash (d.bij.left (d.bij.right x) == x))
;         (any_result: Prims.squash (d.bij.left (d.bij.right x) == x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let of_to_pat’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___172))
       (HasType @x1 (FStar.Enumerable.enumerable uu___172 @x0))
       (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(17,2-17,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Enumerable.fst(14,10-14,34); use=FStar.Enumerable.fst(17,2-17,20)
              (or
               label_2
               ;; def=FStar.Enumerable.fst(14,10-14,34); use=FStar.Enumerable.fst(17,2-17,20)
               (=
                (FStar.Enumerable.of_nat
                 uu___172
                 @x0
                 @x1
                 (FStar.Enumerable.to_nat uu___172 @x0 @x1 @x2))
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(17,2-17,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(17,2-17,20)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(17,2-17,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(17,2-17,20)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(17,2-17,20)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 uu___172 @x0 @x1 @x2))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(17,2-17,20)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_4143cacac49cd7ae5f0c8b64c56efa06 uu___172 @x0 @x1 @x2))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(17,2-17,20)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(17,2-17,20)
                (ApplyTT @x3 @x5)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Enumerable.of_to_pat, 1)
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
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun Prims.op_Star (Term Term) Term)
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
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___322 () Universe)
; universe local constant
(declare-fun uu___323 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t1: Type)
;   (t2: Type)
;   (d1: FStar.Enumerable.enumerable t1)
;   (d2: FStar.Enumerable.enumerable t2).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == t1 & t2 ==>
;     (forall (any_result: Prims.int).
;         FStar.Enumerable.cardinal t1 * FStar.Enumerable.cardinal t2 == any_result ==>
;         FStar.Enumerable.cardinal t1 * FStar.Enumerable.cardinal t2 >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let enumerable_prod’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___322))
       (HasType @x1 (Tm_type uu___323))
       (HasType @x2 (FStar.Enumerable.enumerable uu___322 @x0))
       (HasType @x3 (FStar.Enumerable.enumerable uu___323 @x1)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Enumerable.fsti(40,2-41,55)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_max uu___322 uu___323)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Enumerable.fsti(40,2-41,55)
          (= @x4 (FStar.Pervasives.Native.tuple2 uu___322 uu___323 @x0 @x1)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fsti(40,2-41,55)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.int)
             ;; def=FStar.Enumerable.fsti(11,14-40,45); use=FStar.Enumerable.fsti(40,2-41,55)
             (=
              (Prims.op_Star
               (FStar.Enumerable.cardinal uu___322 @x0 @x2)
               (FStar.Enumerable.cardinal uu___323 @x1 @x3))
              @x5))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fsti(40,14-40,45)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fsti(40,14-40,45)
             (>=
              (BoxInt_proj_0
               (Prims.op_Star
                (FStar.Enumerable.cardinal uu___322 @x0 @x2)
                (FStar.Enumerable.cardinal uu___323 @x1 @x3)))
              (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Enumerable.enumerable_prod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Pervasives.Inl (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Inr (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.either (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.either@tok (Universe Universe) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Inl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 448)
  (=
   __@x0
   (FStar.Pervasives.Inl
    (FStar.Pervasives.Inl_@0 __@x0)
    (FStar.Pervasives.Inl_@1 __@x0)
    (FStar.Pervasives.Inl_@a __@x0)
    (FStar.Pervasives.Inl_@b __@x0)
    (FStar.Pervasives.Inl_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Inr ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 453)
  (=
   __@x0
   (FStar.Pervasives.Inr
    (FStar.Pervasives.Inr_@0 __@x0)
    (FStar.Pervasives.Inr_@1 __@x0)
    (FStar.Pervasives.Inr_@a __@x0)
    (FStar.Pervasives.Inr_@b __@x0)
    (FStar.Pervasives.Inr_@v __@x0)))))
; Assumption: FStar.Pervasives.either__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.either__uu___haseq; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.either__uu___haseq.1))
    :qid assumption_FStar.Pervasives.either__uu___haseq))
  :named assumption_FStar.Pervasives.either__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 448 (Term_constr_id (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inl))
  :named constructor_distinct_FStar.Pervasives.Inl))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 453 (Term_constr_id (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inr))
  :named constructor_distinct_FStar.Pervasives.Inr))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 441 (Term_constr_id (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.either))
  :named constructor_distinct_FStar.Pervasives.either))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inl))
  :named data_elim_FStar.Pervasives.Inl))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inr))
  :named data_elim_FStar.Pervasives.Inr))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inl@tok))
  :named data_typing_intro_FStar.Pervasives.Inl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inr@tok))
  :named data_typing_intro_FStar.Pervasives.Inr@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 442 (Term_constr_id (FStar.Pervasives.either@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.either@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.either@tok))
  :named fresh_token_FStar.Pervasives.either@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5))
     (or
      (and
       (is-FStar.Pervasives.Inl @x1)
       (= @u2 (FStar.Pervasives.Inl_@0 @x1))
       (= @u3 (FStar.Pervasives.Inl_@1 @x1))
       (= @x4 (FStar.Pervasives.Inl_@a @x1))
       (= @x5 (FStar.Pervasives.Inl_@b @x1)))
      (and
       (is-FStar.Pervasives.Inr @x1)
       (= @u2 (FStar.Pervasives.Inr_@0 @x1))
       (= @u3 (FStar.Pervasives.Inr_@1 @x1))
       (= @x4 (FStar.Pervasives.Inr_@a @x1))
       (= @x5 (FStar.Pervasives.Inr_@b @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.either))
  :named fuel_guarded_inversion_FStar.Pervasives.either))
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (and
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.either@tok @u0 @u1))
     :pattern ((FStar.Pervasives.either@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.either@tok))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.either@tok.1))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.either @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.either@tok.2)))
  :named kinding_FStar.Pervasives.either@tok))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@0 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@0))
  :named projection_inverse_FStar.Pervasives.Inl_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@1 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@1))
  :named projection_inverse_FStar.Pervasives.Inl_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@a (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@a))
  :named projection_inverse_FStar.Pervasives.Inl_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@b (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@b))
  :named projection_inverse_FStar.Pervasives.Inl_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@v (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@v))
  :named projection_inverse_FStar.Pervasives.Inl_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@0 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@0))
  :named projection_inverse_FStar.Pervasives.Inr_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@1 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@1))
  :named projection_inverse_FStar.Pervasives.Inr_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@a (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@a))
  :named projection_inverse_FStar.Pervasives.Inr_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@b (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@b))
  :named projection_inverse_FStar.Pervasives.Inr_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@v (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@v))
  :named projection_inverse_FStar.Pervasives.Inr_@v))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inl))
  :named subterm_ordering_FStar.Pervasives.Inl))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inr))
  :named subterm_ordering_FStar.Pervasives.Inr))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.either@tok))
  :named token_correspondence_FStar.Pervasives.either@tok))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___320 () Universe)
; universe local constant
(declare-fun uu___321 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t1: Type)
;   (t2: Type)
;   (d1: FStar.Enumerable.enumerable t1)
;   (d2: FStar.Enumerable.enumerable t2).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == FStar.Pervasives.either t1 t2 ==>
;     (forall (any_result: Prims.int).
;         FStar.Enumerable.cardinal t1 + FStar.Enumerable.cardinal t2 == any_result ==>
;         FStar.Enumerable.cardinal t1 + FStar.Enumerable.cardinal t2 >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let enumerable_sum’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___320))
       (HasType @x1 (Tm_type uu___321))
       (HasType @x2 (FStar.Enumerable.enumerable uu___320 @x0))
       (HasType @x3 (FStar.Enumerable.enumerable uu___321 @x1)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Enumerable.fsti(48,2-49,60)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_max uu___320 uu___321)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Enumerable.fsti(48,2-49,60)
          (= @x4 (FStar.Pervasives.either uu___320 uu___321 @x0 @x1)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fsti(48,2-49,60)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.int)
             ;; def=FStar.Enumerable.fsti(11,14-48,45); use=FStar.Enumerable.fsti(48,2-49,60)
             (=
              (Prims.op_Addition
               (FStar.Enumerable.cardinal uu___320 @x0 @x2)
               (FStar.Enumerable.cardinal uu___321 @x1 @x3))
              @x5))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fsti(48,14-48,45)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fsti(48,14-48,45)
             (>=
              (BoxInt_proj_0
               (Prims.op_Addition
                (FStar.Enumerable.cardinal uu___320 @x0 @x2)
                (FStar.Enumerable.cardinal uu___321 @x1 @x3)))
              (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Enumerable.enumerable_sum, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.Bijection.__proj__Mkbijection__item__left_right
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Bijection.__proj__Mkbijection__item__left_right@tok (Universe Universe) Term)
(declare-fun
 FStar.Bijection.__proj__Mkbijection__item__right_left
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Bijection.__proj__Mkbijection__item__right_left@tok (Universe Universe) Term)
(declare-fun FStar.Bijection.bij_comp (Universe Universe Universe Term Term Term Term Term) Term)
(declare-fun FStar.Bijection.bij_sym (Universe Universe Term Term Term) Term)
(declare-fun FStar.Bijection.oo (Universe Universe Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_51504a7914c354287ba52771935b3a00 (Term Term Universe Universe Term Term) Term)
(declare-fun
 Tm_abs_a6f256f656d63ff2628546f6d6bf20e2
 (Term Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_f24714c538deadfa7e2d4f63e7a3f106
 (Term Universe Universe Universe Term Term Term Term)
 Term)
; x: a -> Prims.squash (projectee.left (projectee.right x) == x)
(declare-fun Tm_arrow_627bcf56012300e4469ebee878e555ad (Term Universe Universe Term Term) Term)
; y: b -> Prims.squash (projectee.right (projectee.left y) == y)
(declare-fun Tm_arrow_639fb86eafca03dd3a88807b06edb60c (Term Universe Universe Term Term) Term)
; x: a -> Prims.squash (oo ab.left bc.left (oo bc.right ab.right x) == x)
(declare-fun
 Tm_arrow_6d70ea484beaf6c8164131b69e23fefc
 (Term Universe Universe Universe Term Term Term Term)
 Term)
; projectee: bijection a b   -> Prims.GTot (y: b -> Prims.squash (projectee.right (projectee.left y) == y))
(declare-fun Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e (Universe Universe) Term)
; projectee: bijection a b   -> Prims.GTot (x: a -> Prims.squash (projectee.left (projectee.right x) == x))
(declare-fun Tm_arrow_d56333a8396b1b84e7de7c0febdd324e (Universe Universe) Term)
; x: c -> Prims.squash (oo bc.right ab.right (oo ab.left bc.left x) == x)
(declare-fun
 Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62
 (Term Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 (Universe Universe Term Term Term Term) Term)
(declare-fun
 Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 Tm_refine_b7357fb4033f2c6404153de514e618d5
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right_left@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_977ac522ac734075410c0f5669c89ba9))
  :named @kick_partial_app_977ac522ac734075410c0f5669c89ba9))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left_right@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_dcc65a5b843974082f4b339f4dc84485))
  :named @kick_partial_app_dcc65a5b843974082f4b339f4dc84485))
; interpretation_Tm_arrow_627bcf56012300e4469ebee878e555ad
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,16-25,50); use=FStar.Bijection.fsti(16,16-25,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_627bcf56012300e4469ebee878e555ad @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Bijection.fsti(16,16-25,50); use=FStar.Bijection.fsti(16,16-25,50)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 @u2 @u3 @x1 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Bijection_interpretation_Tm_arrow_627bcf56012300e4469ebee878e555ad.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_627bcf56012300e4469ebee878e555ad @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_arrow_627bcf56012300e4469ebee878e555ad))
  :named FStar.Bijection_interpretation_Tm_arrow_627bcf56012300e4469ebee878e555ad))
; interpretation_Tm_arrow_639fb86eafca03dd3a88807b06edb60c
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,18-26,50); use=FStar.Bijection.fsti(16,18-26,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_639fb86eafca03dd3a88807b06edb60c @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Bijection.fsti(16,18-26,50); use=FStar.Bijection.fsti(16,18-26,50)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 @u2 @u3 @x4 @x1 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Bijection_interpretation_Tm_arrow_639fb86eafca03dd3a88807b06edb60c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_639fb86eafca03dd3a88807b06edb60c @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_arrow_639fb86eafca03dd3a88807b06edb60c))
  :named FStar.Bijection_interpretation_Tm_arrow_639fb86eafca03dd3a88807b06edb60c))
; interpretation_Tm_arrow_6d70ea484beaf6c8164131b69e23fefc
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-74,16); use=FStar.Bijection.fsti(74,37-79,70)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d70ea484beaf6c8164131b69e23fefc @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.Bijection.fsti(25,22-74,16); use=FStar.Bijection.fsti(74,37-79,70)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 @x1)
         (HasType
          (ApplyTT @x0 @x9)
          (Tm_refine_b7357fb4033f2c6404153de514e618d5 @u2 @u3 @u4 @x5 @x6 @x1 @x7 @x8 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Bijection_interpretation_Tm_arrow_6d70ea484beaf6c8164131b69e23fefc.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_6d70ea484beaf6c8164131b69e23fefc @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid FStar.Bijection_interpretation_Tm_arrow_6d70ea484beaf6c8164131b69e23fefc))
  :named FStar.Bijection_interpretation_Tm_arrow_6d70ea484beaf6c8164131b69e23fefc))
; interpretation_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-26,50); use=FStar.Bijection.fsti(16,5-26,50)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e @u1 @u2))
     (and
      ;; def=FStar.Bijection.fsti(16,5-26,50); use=FStar.Bijection.fsti(16,5-26,50)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Bijection.bijection @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_arrow_639fb86eafca03dd3a88807b06edb60c @x4 @u2 @u1 @x3 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e.1))
      (IsTotFun @x0)
      ;; def=FStar.Bijection.fsti(16,5-26,50); use=FStar.Bijection.fsti(16,5-26,50)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e.2))
      ;; def=FStar.Bijection.fsti(16,5-26,50); use=FStar.Bijection.fsti(16,5-26,50)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Bijection_interpretation_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e @u1 @u2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e))
  :named FStar.Bijection_interpretation_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e))
; interpretation_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-25,50); use=FStar.Bijection.fsti(16,5-25,50)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d56333a8396b1b84e7de7c0febdd324e @u1 @u2))
     (and
      ;; def=FStar.Bijection.fsti(16,5-25,50); use=FStar.Bijection.fsti(16,5-25,50)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Bijection.bijection @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_arrow_627bcf56012300e4469ebee878e555ad @x3 @u1 @u2 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e.1))
      (IsTotFun @x0)
      ;; def=FStar.Bijection.fsti(16,5-25,50); use=FStar.Bijection.fsti(16,5-25,50)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e.2))
      ;; def=FStar.Bijection.fsti(16,5-25,50); use=FStar.Bijection.fsti(16,5-25,50)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Bijection_interpretation_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d56333a8396b1b84e7de7c0febdd324e @u1 @u2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e))
  :named FStar.Bijection_interpretation_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e))
; interpretation_Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,22-74,22); use=FStar.Bijection.fsti(74,56-79,70)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.Bijection.fsti(26,22-74,22); use=FStar.Bijection.fsti(74,56-79,70)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 @x1)
         (HasType
          (ApplyTT @x0 @x9)
          (Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747 @u2 @u3 @u4 @x5 @x6 @x1 @x7 @x8 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Bijection_interpretation_Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid FStar.Bijection_interpretation_Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62))
  :named FStar.Bijection_interpretation_Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62))
; Equation for FStar.Bijection.bij_comp
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(74,4-74,12); use=FStar.Bijection.fsti(74,4-74,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (FStar.Bijection.bij_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Bijection.Mkbijection
      @u0
      @u2
      @x3
      @x5
      (FStar.Bijection.oo
       @u0
       @u1
       @u2
       @x3
       @x4
       @x5
       (FStar.Bijection.__proj__Mkbijection__item__right @u1 @u2 @x4 @x5 @x7)
       (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x3 @x4 @x6))
      (FStar.Bijection.oo
       @u2
       @u1
       @u0
       @x5
       @x4
       @x3
       (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x3 @x4 @x6)
       (FStar.Bijection.__proj__Mkbijection__item__left @u1 @u2 @x4 @x5 @x7))
      (Tm_abs_a6f256f656d63ff2628546f6d6bf20e2 @x3 @u0 @u2 @u1 @x5 @x4 @x6 @x7)
      (Tm_abs_f24714c538deadfa7e2d4f63e7a3f106 @x5 @u2 @u0 @u1 @x3 @x4 @x7 @x6)))
    :pattern ((FStar.Bijection.bij_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.Bijection.bij_comp))
  :named equation_FStar.Bijection.bij_comp))
; Equation for FStar.Bijection.bij_sym
;;; Fact-ids: Name FStar.Bijection.bij_sym; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(66,4-66,11); use=FStar.Bijection.fsti(66,4-66,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.bij_sym @u0 @u1 @x2 @x3 @x4)
     (FStar.Bijection.Mkbijection
      @u1
      @u0
      @x3
      @x2
      (FStar.Bijection.__proj__Mkbijection__item__left @u0 @u1 @x2 @x3 @x4)
      (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
      (FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4)
      (FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Bijection.bij_sym @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Bijection.bij_sym))
  :named equation_FStar.Bijection.bij_sym))
; Equation for FStar.Bijection.oo
;;; Fact-ids: Name FStar.Bijection.oo; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(10,4-10,6); use=FStar.Bijection.fsti(10,4-10,6)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_abs_51504a7914c354287ba52771935b3a00 @x3 @x5 @u0 @u2 @x6 @x7))
    :pattern ((FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.Bijection.oo))
  :named equation_FStar.Bijection.oo))
; function token typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,2-25,12); use=FStar.Bijection.fsti(25,2-25,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Bijection.__proj__Mkbijection__item__left_right@tok @u0 @u1)
     (Tm_arrow_d56333a8396b1b84e7de7c0febdd324e @u0 @u1))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left_right@tok @u0 @u1))
    :qid function_token_typing_FStar.Bijection.__proj__Mkbijection__item__left_right))
  :named function_token_typing_FStar.Bijection.__proj__Mkbijection__item__left_right))
; function token typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,2-26,12); use=FStar.Bijection.fsti(26,2-26,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Bijection.__proj__Mkbijection__item__right_left@tok @u0 @u1)
     (Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e @u0 @u1))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right_left@tok @u0 @u1))
    :qid function_token_typing_FStar.Bijection.__proj__Mkbijection__item__right_left))
  :named function_token_typing_FStar.Bijection.__proj__Mkbijection__item__right_left))
; haseq for Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(26,29-26,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_47ff2679a8a8ffdeaaf000fbb76d8069))
  :named haseqTm_refine_47ff2679a8a8ffdeaaf000fbb76d8069))
; haseq for Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(25,29-25,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_6c374fb37c3a2e5ba384f4dc8b772004))
  :named haseqTm_refine_6c374fb37c3a2e5ba384f4dc8b772004))
; haseq for Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(76,2-79,70)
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
       U_zero
       (Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_98fd15b14a750c0d77ed8bf0b4fea747))
  :named haseqTm_refine_98fd15b14a750c0d77ed8bf0b4fea747))
; haseq for Tm_refine_b7357fb4033f2c6404153de514e618d5
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(76,2-79,70)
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
       U_zero
       (Tm_refine_b7357fb4033f2c6404153de514e618d5 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_b7357fb4033f2c6404153de514e618d5 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_b7357fb4033f2c6404153de514e618d5))
  :named haseqTm_refine_b7357fb4033f2c6404153de514e618d5))
; interpretation_Tm_abs_51504a7914c354287ba52771935b3a00
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,77-14,84); use=FStar.Injection.fsti(14,77-14,84)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_51504a7914c354287ba52771935b3a00 @x1 @x2 @u3 @u4 @x5 @x6) @x0)
     (ApplyTT @x5 (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_51504a7914c354287ba52771935b3a00 @x1 @x2 @u3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_51504a7914c354287ba52771935b3a00))
  :named interpretation_Tm_abs_51504a7914c354287ba52771935b3a00))
; interpretation_Tm_abs_a6f256f656d63ff2628546f6d6bf20e2
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(79,25-79,68); use=FStar.Bijection.fsti(79,25-79,68)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_a6f256f656d63ff2628546f6d6bf20e2 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left_right@tok @u2 @u4) @x1)
        @x6)
       @x7)
      @x0))
    :pattern
     ((ApplyTT (Tm_abs_a6f256f656d63ff2628546f6d6bf20e2 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_a6f256f656d63ff2628546f6d6bf20e2))
  :named interpretation_Tm_abs_a6f256f656d63ff2628546f6d6bf20e2))
; interpretation_Tm_abs_f24714c538deadfa7e2d4f63e7a3f106
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(78,25-78,67); use=FStar.Bijection.fsti(78,25-78,67)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_f24714c538deadfa7e2d4f63e7a3f106 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right_left@tok @u4 @u2) @x6)
        @x1)
       @x7)
      @x0))
    :pattern
     ((ApplyTT (Tm_abs_f24714c538deadfa7e2d4f63e7a3f106 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_f24714c538deadfa7e2d4f63e7a3f106))
  :named interpretation_Tm_abs_f24714c538deadfa7e2d4f63e7a3f106))
; kinding_Tm_arrow_627bcf56012300e4469ebee878e555ad
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,16-25,50); use=FStar.Bijection.fsti(16,16-25,50)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_627bcf56012300e4469ebee878e555ad @x0 @u1 @u2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_627bcf56012300e4469ebee878e555ad @x0 @u1 @u2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_627bcf56012300e4469ebee878e555ad))
  :named kinding_Tm_arrow_627bcf56012300e4469ebee878e555ad))
; kinding_Tm_arrow_639fb86eafca03dd3a88807b06edb60c
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,18-26,50); use=FStar.Bijection.fsti(16,18-26,50)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_639fb86eafca03dd3a88807b06edb60c @x0 @u1 @u2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_639fb86eafca03dd3a88807b06edb60c @x0 @u1 @u2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_639fb86eafca03dd3a88807b06edb60c))
  :named kinding_Tm_arrow_639fb86eafca03dd3a88807b06edb60c))
; kinding_Tm_arrow_6d70ea484beaf6c8164131b69e23fefc
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-74,16); use=FStar.Bijection.fsti(74,37-79,70)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_arrow_6d70ea484beaf6c8164131b69e23fefc @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_arrow_6d70ea484beaf6c8164131b69e23fefc @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type @u1)))
    :qid kinding_Tm_arrow_6d70ea484beaf6c8164131b69e23fefc))
  :named kinding_Tm_arrow_6d70ea484beaf6c8164131b69e23fefc))
; kinding_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-26,50); use=FStar.Bijection.fsti(16,5-26,50)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e))
  :named kinding_Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e))
; kinding_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-25,50); use=FStar.Bijection.fsti(16,5-25,50)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_d56333a8396b1b84e7de7c0febdd324e @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_d56333a8396b1b84e7de7c0febdd324e @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e))
  :named kinding_Tm_arrow_d56333a8396b1b84e7de7c0febdd324e))
; kinding_Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,22-74,22); use=FStar.Bijection.fsti(74,56-79,70)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type @u1)))
    :qid kinding_Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62))
  :named kinding_Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62))
; Projector equation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,2-25,12); use=FStar.Bijection.fsti(25,2-25,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4)
     (FStar.Bijection.Mkbijection_@left_right @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Bijection.Mkbijection_@left_right))
  :named proj_equation_FStar.Bijection.Mkbijection_@left_right))
; Projector equation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,2-26,12); use=FStar.Bijection.fsti(26,2-26,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4)
     (FStar.Bijection.Mkbijection_@right_left @x4))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Bijection.Mkbijection_@right_left))
  :named proj_equation_FStar.Bijection.Mkbijection_@right_left))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(26,29-26,50)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(26,29-26,50)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u3 @u2) @x4) @x5)
         @x6)
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u3 @u2) @x4) @x5)
          @x6)
         @x7))
       @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069))
  :named refinement_interpretation_Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(25,29-25,50)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(25,29-25,50)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u3) @x4) @x5)
         @x6)
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u3) @x4) @x5)
          @x6)
         @x7))
       @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004))
  :named refinement_interpretation_Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(76,2-79,70)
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
      (Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(76,2-79,70)
      (=
       (ApplyTT
        (FStar.Bijection.oo
         @u3
         @u4
         @u2
         @x5
         @x6
         @x7
         (FStar.Bijection.__proj__Mkbijection__item__right @u4 @u2 @x6 @x7 @x8)
         (FStar.Bijection.__proj__Mkbijection__item__right @u3 @u4 @x5 @x6 @x9))
        (ApplyTT
         (FStar.Bijection.oo
          @u2
          @u4
          @u3
          @x7
          @x6
          @x5
          (FStar.Bijection.__proj__Mkbijection__item__left @u3 @u4 @x5 @x6 @x9)
          (FStar.Bijection.__proj__Mkbijection__item__left @u4 @u2 @x6 @x7 @x8))
         @x10))
       @x10)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747))
  :named refinement_interpretation_Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(76,2-79,70)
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
      (Tm_refine_b7357fb4033f2c6404153de514e618d5 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(76,2-79,70)
      (=
       (ApplyTT
        (FStar.Bijection.oo
         @u3
         @u4
         @u2
         @x5
         @x6
         @x7
         (FStar.Bijection.__proj__Mkbijection__item__left @u2 @u4 @x7 @x6 @x8)
         (FStar.Bijection.__proj__Mkbijection__item__left @u4 @u3 @x6 @x5 @x9))
        (ApplyTT
         (FStar.Bijection.oo
          @u2
          @u4
          @u3
          @x7
          @x6
          @x5
          (FStar.Bijection.__proj__Mkbijection__item__right @u4 @u3 @x6 @x5 @x9)
          (FStar.Bijection.__proj__Mkbijection__item__right @u2 @u4 @x7 @x6 @x8))
         @x10))
       @x10)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_b7357fb4033f2c6404153de514e618d5 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_b7357fb4033f2c6404153de514e618d5))
  :named refinement_interpretation_Tm_refine_b7357fb4033f2c6404153de514e618d5))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(26,29-26,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069))
  :named refinement_kinding_Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(25,29-25,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004))
  :named refinement_kinding_Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(76,2-79,70)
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
     (Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747))
  :named refinement_kinding_Tm_refine_98fd15b14a750c0d77ed8bf0b4fea747))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(76,2-79,70)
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
     (Tm_refine_b7357fb4033f2c6404153de514e618d5 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_b7357fb4033f2c6404153de514e618d5 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b7357fb4033f2c6404153de514e618d5))
  :named refinement_kinding_Tm_refine_b7357fb4033f2c6404153de514e618d5))
; Name-token correspondence
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,2-25,12); use=FStar.Bijection.fsti(25,2-25,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Bijection.fsti(25,2-25,12); use=FStar.Bijection.fsti(25,2-25,12)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left_right@tok @u0 @u1) @x2)
         @x3)
        @x4)
       (FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left_right@tok @u0 @u1) @x2)
          @x3)
         @x4))
      :pattern ((FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Bijection.__proj__Mkbijection__item__left_right.1))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left_right@tok @u0 @u1))
    :qid token_correspondence_FStar.Bijection.__proj__Mkbijection__item__left_right))
  :named token_correspondence_FStar.Bijection.__proj__Mkbijection__item__left_right))
; Name-token correspondence
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,2-26,12); use=FStar.Bijection.fsti(26,2-26,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Bijection.fsti(26,2-26,12); use=FStar.Bijection.fsti(26,2-26,12)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right_left@tok @u0 @u1) @x2)
         @x3)
        @x4)
       (FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right_left@tok @u0 @u1) @x2)
          @x3)
         @x4))
      :pattern ((FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Bijection.__proj__Mkbijection__item__right_left.1))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right_left@tok @u0 @u1))
    :qid token_correspondence_FStar.Bijection.__proj__Mkbijection__item__right_left))
  :named token_correspondence_FStar.Bijection.__proj__Mkbijection__item__right_left))
; free var typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__left_right; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,2-25,12); use=FStar.Bijection.fsti(25,2-25,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.bijection @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_627bcf56012300e4469ebee878e555ad @x2 @u0 @u1 @x3 @x4)))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__left_right @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.__proj__Mkbijection__item__left_right))
  :named typing_FStar.Bijection.__proj__Mkbijection__item__left_right))
; free var typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkbijection__item__right_left; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,2-26,12); use=FStar.Bijection.fsti(26,2-26,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.bijection @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_639fb86eafca03dd3a88807b06edb60c @x3 @u1 @u0 @x2 @x4)))
    :pattern ((FStar.Bijection.__proj__Mkbijection__item__right_left @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.__proj__Mkbijection__item__right_left))
  :named typing_FStar.Bijection.__proj__Mkbijection__item__right_left))
; free var typing
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(74,4-74,12); use=FStar.Bijection.fsti(74,4-74,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x3 @x4))
      (HasType @x7 (FStar.Bijection.op_Equals_Tilde @u1 @u2 @x4 @x5)))
     (HasType
      (FStar.Bijection.bij_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Bijection.op_Equals_Tilde @u0 @u2 @x3 @x5)))
    :pattern ((FStar.Bijection.bij_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.Bijection.bij_comp))
  :named typing_FStar.Bijection.bij_comp))
; free var typing
;;; Fact-ids: Name FStar.Bijection.bij_sym; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(66,4-66,11); use=FStar.Bijection.fsti(66,4-66,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.bij_sym @u0 @u1 @x2 @x3 @x4)
      (FStar.Bijection.op_Equals_Tilde @u1 @u0 @x3 @x2)))
    :pattern ((FStar.Bijection.bij_sym @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.bij_sym))
  :named typing_FStar.Bijection.bij_sym))
; free var typing
;;; Fact-ids: Name FStar.Bijection.oo; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(10,4-10,6); use=FStar.Bijection.fsti(10,4-10,6)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u1 @u2))
      (HasType @x7 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u0 @u1)))
     (HasType
      (FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x5 @u0 @u2)))
    :pattern ((FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.Bijection.oo))
  :named typing_FStar.Bijection.oo))
; typing_Tm_abs_51504a7914c354287ba52771935b3a00
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,77-14,84); use=FStar.Injection.fsti(14,77-14,84)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_51504a7914c354287ba52771935b3a00 @x0 @x1 @u2 @u3 @x4 @x5)
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_51504a7914c354287ba52771935b3a00 @x0 @x1 @u2 @u3 @x4 @x5))
    :qid typing_Tm_abs_51504a7914c354287ba52771935b3a00))
  :named typing_Tm_abs_51504a7914c354287ba52771935b3a00))
; typing_Tm_abs_a6f256f656d63ff2628546f6d6bf20e2
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(79,25-79,68); use=FStar.Bijection.fsti(79,25-79,68)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_abs_a6f256f656d63ff2628546f6d6bf20e2 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_arrow_6d70ea484beaf6c8164131b69e23fefc @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :pattern ((Tm_abs_a6f256f656d63ff2628546f6d6bf20e2 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_a6f256f656d63ff2628546f6d6bf20e2))
  :named typing_Tm_abs_a6f256f656d63ff2628546f6d6bf20e2))
; typing_Tm_abs_f24714c538deadfa7e2d4f63e7a3f106
;;; Fact-ids: Name FStar.Bijection.bij_comp; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(78,25-78,67); use=FStar.Bijection.fsti(78,25-78,67)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_abs_f24714c538deadfa7e2d4f63e7a3f106 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :pattern ((Tm_abs_f24714c538deadfa7e2d4f63e7a3f106 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_f24714c538deadfa7e2d4f63e7a3f106))
  :named typing_Tm_abs_f24714c538deadfa7e2d4f63e7a3f106))
(push) ;; push{1
; universe local constant
(declare-fun uu___131 () Universe)
; universe local constant
(declare-fun uu___132 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (d1: FStar.Enumerable.enumerable a)
;   (d2: FStar.Enumerable.enumerable b)
;   (bij: FStar.Bijection.bijection a b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Enumerable.cardinal a == FStar.Enumerable.cardinal b ==> p pure_result) ==>
;     (forall (b:
;         FStar.Fin.fin (FStar.Enumerable.cardinal a) =~ FStar.Fin.fin (FStar.Enumerable.cardinal b)).
;         FStar.Bijection.bij_comp (FStar.Bijection.bij_comp (FStar.Bijection.bij_sym d1.bij) bij)
;           d2.bij ==
;         b ==>
;         (forall (any_result: Prims.nat).
;             FStar.Enumerable.cardinal a == any_result ==>
;             (forall (any_result: Prims.nat).
;                 FStar.Enumerable.cardinal b == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.Enumerable.cardinal a == FStar.Enumerable.cardinal b ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bijection_implies_equal_cardinal’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___131))
       (HasType @x1 (Tm_type uu___132))
       (HasType @x2 (FStar.Enumerable.enumerable uu___131 @x0))
       (HasType @x3 (FStar.Enumerable.enumerable uu___132 @x1))
       (HasType @x4 (FStar.Bijection.bijection uu___131 uu___132 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(23,3-27,55)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Enumerable.fst(22,10-22,42); use=FStar.Enumerable.fst(23,3-27,55)
              (or
               label_2
               ;; def=FStar.Enumerable.fst(22,10-22,42); use=FStar.Enumerable.fst(23,3-27,55)
               (=
                (FStar.Enumerable.cardinal uu___131 @x0 @x2)
                (FStar.Enumerable.cardinal uu___132 @x1 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(23,3-27,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(23,3-27,55)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(23,3-27,55)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(23,3-27,55)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(23,3-27,55)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (FStar.Bijection.op_Equals_Tilde
               U_zero
               U_zero
               (FStar.Fin.fin (FStar.Enumerable.cardinal uu___131 @x0 @x2))
               (FStar.Fin.fin (FStar.Enumerable.cardinal uu___132 @x1 @x3))))
             ;; def=FStar.Enumerable.fst(24,8-25,53); use=FStar.Enumerable.fst(24,8-25,53)
             (=
              (FStar.Bijection.bij_comp
               U_zero
               uu___132
               U_zero
               (FStar.Fin.fin
                (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___131 @x0 @x2))
               @x1
               (FStar.Fin.fin
                (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___132 @x1 @x3))
               (FStar.Bijection.bij_comp
                U_zero
                uu___131
                uu___132
                (FStar.Fin.fin
                 (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___131 @x0 @x2))
                @x0
                @x1
                (FStar.Bijection.bij_sym
                 uu___131
                 U_zero
                 @x0
                 (FStar.Fin.fin
                  (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___131 @x0 @x2))
                 (FStar.Enumerable.__proj__Mkenumerable__item__bij uu___131 @x0 @x2))
                @x4)
               (FStar.Enumerable.__proj__Mkenumerable__item__bij uu___132 @x1 @x3))
              @x6))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(23,3-27,55)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.nat)
                ;; def=FStar.Bijection.fsti(160,20-160,22); use=FStar.Enumerable.fst(23,3-27,55)
                (= (FStar.Enumerable.cardinal uu___131 @x0 @x2) @x7))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(23,3-27,55)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 Prims.nat)
                   ;; def=FStar.Bijection.fsti(160,23-160,25); use=FStar.Enumerable.fst(23,3-27,55)
                   (= (FStar.Enumerable.cardinal uu___132 @x1 @x3) @x8))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(27,4-27,18)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 Prims.unit)
                      ;; def=FStar.Bijection.fsti(161,10-161,20); use=FStar.Enumerable.fst(27,4-27,18)
                      (=
                       (FStar.Enumerable.cardinal uu___131 @x0 @x2)
                       (FStar.Enumerable.cardinal uu___132 @x1 @x3)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(27,4-27,18)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(27,4-27,18)
                      (ApplyTT @x5 @x9)))
                    :qid @query.6)))
                 :qid @query.5)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Enumerable.bijection_implies_equal_cardinal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Functions.is_inj (Universe Universe Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_595f139d091b49f00427621a6c2c3958 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a (Term Universe Universe Term Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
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
; Equation for FStar.Functions.is_inj
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4)
     (Prims.l_Forall @u0 @x2 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x2 @u0 @u1 @x3 @x4)))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid defn_equation_FStar.Functions.is_inj))
  :named defn_equation_FStar.Functions.is_inj))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Functions.is_inj
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
     ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 @x2)
         (HasType @x6 @x2)
         ;; def=FStar.Functions.fsti(9,22-9,34); use=FStar.Functions.fsti(9,22-9,34)
         (= (ApplyTT @x4 @x5) (ApplyTT @x4 @x6)))
        ;; def=FStar.Functions.fsti(9,39-9,47); use=FStar.Functions.fsti(9,39-9,47)
        (= @x5 @x6))
       :qid equation_FStar.Functions.is_inj.1)))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.is_inj))
  :named equation_FStar.Functions.is_inj))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
; interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u2 @u3 @x4 @x5) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958))
  :named interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958))
; interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.eq2 @u3 @x4 (ApplyTT @x5 @x6) (ApplyTT @x5 @x0))
      (Prims.eq2 @u2 @x1 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
  :named interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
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
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u0 @u2 @x3 @x4)))
     ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 @x1)
         (HasType @x6 @x1)
         ;; def=FStar.Functions.fsti(9,22-9,34); use=FStar.Functions.fsti(9,22-9,34)
         (= (ApplyTT @x4 @x5) (ApplyTT @x4 @x6)))
        ;; def=FStar.Functions.fsti(9,39-9,47); use=FStar.Functions.fsti(9,39-9,47)
        (= @x5 @x6))
       :qid l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u0 @u2 @x3 @x4))))
    :qid l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8))
  :named l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.is_inj))
  :named typing_FStar.Functions.is_inj))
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
; typing_Tm_abs_595f139d091b49f00427621a6c2c3958
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_595f139d091b49f00427621a6c2c3958 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_595f139d091b49f00427621a6c2c3958 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_595f139d091b49f00427621a6c2c3958))
  :named typing_Tm_abs_595f139d091b49f00427621a6c2c3958))
; typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
  :named typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; _: fin n1 -> Prims.GTot (fin n2)
(declare-fun Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 (Term Term) Term)
; kinding_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(30,7-30,30); use=FStar.Enumerable.fst(30,7-30,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
  :named kinding_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(30,7-30,30); use=FStar.Enumerable.fst(30,7-30,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x2 @x3)))
    :qid FStar.Enumerable_pre_typing_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
  :named FStar.Enumerable_pre_typing_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
; interpretation_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(30,7-30,30); use=FStar.Enumerable.fst(30,7-30,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x1 @x2))
     ;; def=FStar.Enumerable.fst(30,7-30,30); use=FStar.Enumerable.fst(30,7-30,30)
     (forall ((@x3 Term))
      (! (implies (HasType @x3 (FStar.Fin.fin @x1)) (HasType (ApplyTT @x0 @x3) (FStar.Fin.fin @x2)))
       :pattern ((ApplyTT @x0 @x3))
       :qid FStar.Enumerable_interpretation_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x1 @x2)))
    :qid FStar.Enumerable_interpretation_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))
  :named FStar.Enumerable_interpretation_Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9))

; Encoding query formula : forall (n1: Prims.nat)
;   (n2: Prims.nat{n2 < n1})
;   (f: (_: FStar.Fin.fin n1 -> Prims.GTot (FStar.Fin.fin n2))).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (x: FStar.Fin.fin n1).
;         (* - Could not prove post-condition *)
;         forall (y: FStar.Fin.fin n1).
;           (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;           Prims.hasEq (FStar.Fin.fin n1)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (exists (x: FStar.Fin.fin n1) (y: FStar.Fin.fin n1). x <> y /\ f x == f y) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit). ~(FStar.Functions.is_inj f) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let no_inj_to_smaller_nat’
(push) ;; push{0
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
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 (Tm_ghost_arrow_4931840ffe37e9c35068731038fa19c9 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Enumerable.fst(32,4-32,28); use=FStar.Enumerable.fst(32,4-32,28)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Enumerable.fst(31,10-31,55); use=FStar.Enumerable.fst(32,4-32,28)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (FStar.Fin.fin @x0))
             ;; def=FStar.Enumerable.fst(31,18-31,54); use=FStar.Enumerable.fst(32,4-32,28)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (FStar.Fin.fin @x0))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(31,34-31,35)
                (or
                 label_1
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(32,4-32,28)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(32,4-32,28)
                  (Prims.hasEq U_zero (FStar.Fin.fin @x0)))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(32,4-32,28)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=FStar.Enumerable.fst(31,10-31,55); use=FStar.Enumerable.fst(32,4-32,28)
               (or
                label_3
                ;; def=FStar.Enumerable.fst(31,10-31,55); use=FStar.Enumerable.fst(32,4-32,28)
                (exists ((@x5 Term) (@x6 Term))
                 (! (and
                   (HasType @x5 (FStar.Fin.fin @x0))
                   (HasType @x6 (FStar.Fin.fin @x0))
                   ;; def=FStar.Enumerable.fst(31,34-31,40); use=FStar.Enumerable.fst(32,4-32,28)
                   (not (= @x5 @x6))
                   ;; def=FStar.Enumerable.fst(31,44-31,54); use=FStar.Enumerable.fst(32,4-32,28)
                   (= (ApplyTT @x2 @x5) (ApplyTT @x2 @x6)))
                  :qid @query.6))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(32,4-32,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(32,4-32,28)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(32,4-32,28)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(32,4-32,28)
                (ApplyTT @x3 @x4)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(32,4-32,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.Functions.fsti(59,10-59,24); use=FStar.Enumerable.fst(32,14-32,20)
              (not
               ;; def=FStar.Functions.fsti(59,13-59,23); use=FStar.Enumerable.fst(32,14-32,20)
               (Valid
                ;; def=FStar.Functions.fsti(59,13-59,23); use=FStar.Enumerable.fst(32,14-32,20)
                (FStar.Functions.is_inj U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(32,4-32,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(32,4-32,28)
              (ApplyTT @x3 @x4)))
            :qid @query.7)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Enumerable.no_inj_to_smaller_nat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bijection.inj_bij (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.image_of (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.in_image (Universe Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.Injection.Mkinjection (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Injection.Mkinjection_@0 (Term) Universe)
; Projector
(declare-fun FStar.Injection.Mkinjection_@1 (Term) Universe)
; Projector
(declare-fun FStar.Injection.Mkinjection_@a (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkinjection_@b (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkinjection_@f (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkinjection_@is_inj (Term) Term)
(declare-fun FStar.Injection.__proj__Mkinjection__item__f (Universe Universe Term Term Term) Term)
(declare-fun FStar.Injection.__proj__Mkinjection__item__f@tok (Universe Universe) Term)
(declare-fun FStar.Injection.image_of (Universe Universe Term Term Term) Term)
(declare-fun FStar.Injection.inj_comp (Universe Universe Universe Term Term Term Term Term) Term)
; Constructor
(declare-fun FStar.Injection.injection (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Injection.injection@tok (Universe Universe) Term)
(declare-fun FStar.Injection.inverse (Universe Universe Term Term Term) Term)
(declare-fun FStar.Injection.inverse_f (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Injection.inverse_f@tok (Universe Universe) Term)
(declare-fun FStar.Injection.oo (Universe Universe Universe Term Term Term Term Term) Term)
(declare-fun FStar.Injection.oo@tok (Universe Universe Universe) Term)
(declare-fun FStar.Injection.op_At_Tilde_Greater (Universe Universe Term Term) Term)
(declare-fun FStar.Tactics.Easy.easy (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Tm_abs_0444ff17271df881c95e77775022ecee (Term Universe Universe Term Term) Term)
(declare-fun
 Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7
 (Term Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_96e32a90a3ce038e9e0436a6c2257362 (Universe Universe Term Term Term) Term)
; x: a -> y: a -> _: Prims.squash (f x == f y) -> Prims.squash (x == y)
(declare-fun Tm_arrow_794eb4df83a869b728182ef72e68a48f (Term Universe Term Universe) Term)
; x: image_of i -> y: image_of i -> _: Prims.squash (inverse_f i x == inverse_f i y)   -> Prims.squash (x == y)
(declare-fun Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 (Universe Universe Term Term Term) Term)
; _: a -> _: a -> _: Prims.squash (bij.right _ == bij.right _) -> Prims.squash (_ == _)
(declare-fun Tm_arrow_9454828086f7614330325e8bac8f307e (Term Universe Universe Term Term) Term)
; g: (_: b -> Prims.GTot c) -> f: (_: a -> Prims.GTot b) -> _: a -> Prims.GTot c
(declare-fun Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac (Universe Universe Universe) Term)
; projectee: injection a b -> Prims.GTot (_: a -> Prims.GTot b)
(declare-fun Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 (Universe Universe) Term)
; x: 'a -> y: 'a -> _: Prims.squash (oo i2.f i1.f x == oo i2.f i1.f y) -> Prims.squash (x == y)
(declare-fun
 Tm_arrow_f5700124ab57f0790c40aa67de02a345
 (Term Universe Universe Universe Term Term Term Term)
 Term)
; i: a @~> b -> y: image_of i -> Prims.GTot a
(declare-fun Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe (Universe Universe) Term)
(declare-fun
 Tm_refine_3077b6ad9f6b190f18dc52ef51224418
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_4c7cb397ca5023c3d2a577b85a263348 (Universe Universe Term Term) Term)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
(declare-fun Tm_refine_5ae787da0a1953691b89797af030520c (Universe Term Term Term) Term)
(declare-fun
 Tm_refine_728ca464818929cac990dc95cc225f9a
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 (Universe Universe Term Term Term) Term)
(declare-fun
 Tm_refine_e3cf51c9a96739ff8fc85c225f71235c
 (Universe Universe Term Term Term Term Term)
 Term)
; Discriminator definition
(define-fun is-FStar.Injection.Mkinjection ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 154)
  (=
   __@x0
   (FStar.Injection.Mkinjection
    (FStar.Injection.Mkinjection_@0 __@x0)
    (FStar.Injection.Mkinjection_@1 __@x0)
    (FStar.Injection.Mkinjection_@a __@x0)
    (FStar.Injection.Mkinjection_@b __@x0)
    (FStar.Injection.Mkinjection_@f __@x0)
    (FStar.Injection.Mkinjection_@is_inj __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.lem_pat; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_03f6a6981f19b275dbd6a1f2216d0463))
  :named @kick_partial_app_03f6a6981f19b275dbd6a1f2216d0463))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_inj; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_1628ee9ae090c3ed86d543395478293a))
  :named @kick_partial_app_1628ee9ae090c3ed86d543395478293a))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_2be080d61ba8abe13f569ece20fb43f0))
  :named @kick_partial_app_2be080d61ba8abe13f569ece20fb43f0))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.lem_pat; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_3300318498a1eedce5b4159cb7431ec8))
  :named @kick_partial_app_3300318498a1eedce5b4159cb7431ec8))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.op_Bar_Tilde_Greater; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_636e5b0c6e838714cb940a4e23dd9777))
  :named @kick_partial_app_636e5b0c6e838714cb940a4e23dd9777))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_prod; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_7c3208647e9738304344f92607e2d9fd))
  :named @kick_partial_app_7c3208647e9738304344f92607e2d9fd))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__is_inj; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_882f87c422db74e8854a68acc1c7c225))
  :named @kick_partial_app_882f87c422db74e8854a68acc1c7c225))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_99fa62f097cc246d93e08e28832a21c8))
  :named @kick_partial_app_99fa62f097cc246d93e08e28832a21c8))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_ae58966b149953f78231c4dff9720510))
  :named @kick_partial_app_ae58966b149953f78231c4dff9720510))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inverse_lem; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_b1c4c0f2728bf0baac2f1327ad76fafe))
  :named @kick_partial_app_b1c4c0f2728bf0baac2f1327ad76fafe))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.inverse_f@tok @u0 @u1) @x2) @x3) @x4) @x5))
    :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_ca3f82b7ece7a01e1b4c899d4d50129c))
  :named @kick_partial_app_ca3f82b7ece7a01e1b4c899d4d50129c))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
      @x7))
    :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_f4c707fcef7f7ce876b2ddb225666761))
  :named @kick_partial_app_f4c707fcef7f7ce876b2ddb225666761))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_prod; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_f5c5443ebe23bfcb2e2a9ad0a46faa18))
  :named @kick_partial_app_f5c5443ebe23bfcb2e2a9ad0a46faa18))
; interpretation_Tm_arrow_9454828086f7614330325e8bac8f307e
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(236,45-239,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9454828086f7614330325e8bac8f307e @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(236,45-239,31)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x6 @x1)
          (HasType @x7 @x1)
          (HasType @x8 (Tm_refine_3077b6ad9f6b190f18dc52ef51224418 @u2 @u3 @x1 @x4 @x5 @x6 @x7)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8)
          (Tm_refine_5aa920a17995d0f61a4f940906701385 @u3 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.Bijection_interpretation_Tm_arrow_9454828086f7614330325e8bac8f307e.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(236,45-239,31)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Bijection_interpretation_Tm_arrow_9454828086f7614330325e8bac8f307e.2))
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(236,45-239,31)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 @x1) (HasType @x7 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Bijection_interpretation_Tm_arrow_9454828086f7614330325e8bac8f307e.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9454828086f7614330325e8bac8f307e @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_arrow_9454828086f7614330325e8bac8f307e))
  :named FStar.Bijection_interpretation_Tm_arrow_9454828086f7614330325e8bac8f307e))
; interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 @x1)
          (HasType @x7 (Tm_refine_5ae787da0a1953691b89797af030520c @u2 @x3 @x5 @x6)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Tm_refine_5aa920a17995d0f61a4f940906701385 @u4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f.2))
      ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x1 @u2 @x3 @u4)))
    :qid FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
  :named FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
; interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
          (HasType @x7 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
          (HasType @x8 (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8)
          (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u1 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
         (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6.2))
      ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
          (HasType @x7 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u1 @u2 @x3 @x4 @x5)))
    :qid FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6))
  :named FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6))
; interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u1 @u2 @u3))
     (and
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x5 @x6 @u2 @u3))
          (HasType @x8 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u1 @u2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)
          (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x6 @u1 @u3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.2))
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.3))
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.4))
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x5 @x6 @u2 @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u1 @u2 @u3)))
    :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac))
  :named FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac))
; interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u1 @u2))
     (and
      ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Injection.injection @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u1 @u2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1.2))
      ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u1 @u2)))
    :qid FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1))
  :named FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1))
; interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x9 @x1)
          (HasType @x10 @x1)
          (HasType
           @x11
           (Tm_refine_728ca464818929cac990dc95cc225f9a @u2 @u3 @u4 @x1 @x5 @x6 @x7 @x8 @x9 @x10)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11)
          (Tm_refine_5aa920a17995d0f61a4f940906701385 @u3 @x9 @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345.2))
      ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345))
  :named FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345))
; interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fsti(40,23-40,68)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u1 @u2))
     (and
      ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fsti(40,23-40,68)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Injection.op_At_Tilde_Greater @u1 @u2 @x3 @x4))
          (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fsti(40,23-40,68)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe.2))
      ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fsti(40,23-40,68)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe.3))))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u1 @u2)))
    :qid FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe))
  :named FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 154 (Term_constr_id (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Injection.Mkinjection))
  :named constructor_distinct_FStar.Injection.Mkinjection))
; Constructor distinct
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 141 (Term_constr_id (FStar.Injection.injection @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Injection.injection @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Injection.injection))
  :named constructor_distinct_FStar.Injection.injection))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; data constructor typing elim
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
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
      (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.injection @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x7 @x8 @u1 @u2))
      (HasTypeFuel @u0 @x6 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x7 @u2 @x5 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.injection @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Injection.Mkinjection))
  :named data_elim_FStar.Injection.Mkinjection))
; data constructor typing intro
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u1 @u2))
      (HasTypeFuel @u0 @x6 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x3 @u2 @x5 @u1)))
     (HasTypeFuel
      @u0
      (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.injection @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.injection @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Injection.Mkinjection@tok))
  :named data_typing_intro_FStar.Injection.Mkinjection@tok))
; Equation for FStar.Functions.in_image
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Exists @u0 @x2 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.Functions.in_image))
  :named defn_equation_FStar.Functions.in_image))
; Equation for FStar.Bijection.inj_bij
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(236,4-236,11); use=FStar.Bijection.fsti(236,4-236,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.inj_bij @u0 @u1 @x2 @x3 @x4)
     (FStar.Injection.Mkinjection
      @u0
      @u1
      @x2
      @x3
      (FStar.Bijection.__proj__Mkbijection__item__right @u0 @u1 @x2 @x3 @x4)
      (Tm_abs_0444ff17271df881c95e77775022ecee @x2 @u1 @u0 @x3 @x4)))
    :pattern ((FStar.Bijection.inj_bij @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Bijection.inj_bij))
  :named equation_FStar.Bijection.inj_bij))
; Equation for FStar.Functions.image_of
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(20,4-20,12); use=FStar.Functions.fsti(20,4-20,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4)
     (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.image_of))
  :named equation_FStar.Functions.image_of))
; Equation for FStar.Functions.in_image
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.Functions.fsti(18,2-18,24); use=FStar.Functions.fsti(18,2-18,24)
     (exists ((@x6 Term))
      (! (and
        (HasType @x6 @x2)
        ;; def=FStar.Functions.fsti(18,16-18,24); use=FStar.Functions.fsti(18,16-18,24)
        (= (ApplyTT @x4 @x6) @x5))
       :qid equation_FStar.Functions.in_image.1)))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Functions.in_image))
  :named equation_FStar.Functions.in_image))
; Equation for FStar.Injection.image_of
;;; Fact-ids: Name FStar.Injection.image_of; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(38,4-38,12); use=FStar.Injection.fsti(38,4-38,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)
     (FStar.Functions.image_of
      @u0
      @u1
      @x2
      @x3
      (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Injection.image_of))
  :named equation_FStar.Injection.image_of))
; Equation for FStar.Injection.inj_comp
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(73,4-73,12); use=FStar.Injection.fsti(73,4-73,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (FStar.Injection.inj_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Injection.Mkinjection
      @u0
      @u2
      @x3
      @x5
      (FStar.Injection.oo
       @u0
       @u1
       @u2
       @x3
       @x4
       @x5
       (FStar.Injection.__proj__Mkinjection__item__f @u1 @u2 @x4 @x5 @x7)
       (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x3 @x4 @x6))
      (FStar.Tactics.Easy.easy
       @u0
       (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x3 @u2 @u0 @u1 @x4 @x5 @x7 @x6)
       (Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x3 @u2 @u0 @u1 @x4 @x5 @x7 @x6))))
    :pattern ((FStar.Injection.inj_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.Injection.inj_comp))
  :named equation_FStar.Injection.inj_comp))
; Equation for FStar.Injection.inverse
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(47,4-47,11); use=FStar.Injection.fsti(47,4-47,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4)
     (FStar.Injection.Mkinjection
      @u1
      @u0
      (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)
      @x2
      (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.inverse_f@tok @u0 @u1) @x2) @x3) @x4)
      (FStar.Tactics.Easy.easy
       @u1
       (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u0 @u1 @x2 @x3 @x4)
       (Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u0 @u1 @x2 @x3 @x4))))
    :pattern ((FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Injection.inverse))
  :named equation_FStar.Injection.inverse))
; Equation for FStar.Injection.oo
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_abs_51504a7914c354287ba52771935b3a00 @x3 @x5 @u0 @u2 @x6 @x7))
    :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.Injection.oo))
  :named equation_FStar.Injection.oo))
; Equation for FStar.Injection.op_At_Tilde_Greater
;;; Fact-ids: Name FStar.Injection.op_At_Tilde_Greater; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(26,6-26,9); use=FStar.Injection.fsti(26,6-26,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3)
     (FStar.Injection.injection @u0 @u1 @x2 @x3))
    :pattern ((FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
    :qid equation_FStar.Injection.op_At_Tilde_Greater))
  :named equation_FStar.Injection.op_At_Tilde_Greater))
; Equation for FStar.Tactics.Easy.easy
;;; Fact-ids: Name FStar.Tactics.Easy.easy; Namespace FStar.Tactics.Easy
(assert
 (! ;; def=FStar.Tactics.Easy.fsti(27,4-27,8); use=FStar.Tactics.Easy.fsti(27,4-27,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.Easy.easy @u0 @x1 @x2) @x2)
    :pattern ((FStar.Tactics.Easy.easy @u0 @x1 @x2))
    :qid equation_FStar.Tactics.Easy.easy))
  :named equation_FStar.Tactics.Easy.easy))
; fresh token
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 142 (Term_constr_id (FStar.Injection.injection@tok @u0 @u1)))
    :pattern ((FStar.Injection.injection@tok @u0 @u1))
    :qid fresh_token_FStar.Injection.injection@tok))
  :named fresh_token_FStar.Injection.injection@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Injection.injection @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Injection.Mkinjection @x1)
      (= @u2 (FStar.Injection.Mkinjection_@0 @x1))
      (= @u3 (FStar.Injection.Mkinjection_@1 @x1))
      (= @x4 (FStar.Injection.Mkinjection_@a @x1))
      (= @x5 (FStar.Injection.Mkinjection_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Injection.injection @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Injection.injection))
  :named fuel_guarded_inversion_FStar.Injection.injection))
; function token typing
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1)
     (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u0 @u1))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1))
    :qid function_token_typing_FStar.Injection.__proj__Mkinjection__item__f))
  :named function_token_typing_FStar.Injection.__proj__Mkinjection__item__f))
; function token typing
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(40,4-40,13); use=FStar.Injection.fsti(40,4-40,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Injection.inverse_f@tok @u0 @u1)
     (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u0 @u1))
    :pattern ((FStar.Injection.inverse_f@tok @u0 @u1))
    :qid function_token_typing_FStar.Injection.inverse_f))
  :named function_token_typing_FStar.Injection.inverse_f))
; function token typing
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.Injection.oo@tok @u0 @u1 @u2)
     (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u0 @u1 @u2))
    :pattern ((FStar.Injection.oo@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.Injection.oo))
  :named function_token_typing_FStar.Injection.oo))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; haseq for Tm_refine_3077b6ad9f6b190f18dc52ef51224418
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(238,4-239,31)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_3077b6ad9f6b190f18dc52ef51224418 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_3077b6ad9f6b190f18dc52ef51224418 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_3077b6ad9f6b190f18dc52ef51224418))
  :named haseqTm_refine_3077b6ad9f6b190f18dc52ef51224418))
; haseq for Tm_refine_4c7cb397ca5023c3d2a577b85a263348
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named haseqTm_refine_4c7cb397ca5023c3d2a577b85a263348))
; haseq for Tm_refine_5aa920a17995d0f61a4f940906701385
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))))
    :qid haseqTm_refine_5aa920a17995d0f61a4f940906701385))
  :named haseqTm_refine_5aa920a17995d0f61a4f940906701385))
; haseq for Tm_refine_5ae787da0a1953691b89797af030520c
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(21,25-21,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5ae787da0a1953691b89797af030520c @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5ae787da0a1953691b89797af030520c @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5ae787da0a1953691b89797af030520c))
  :named haseqTm_refine_5ae787da0a1953691b89797af030520c))
; haseq for Tm_refine_728ca464818929cac990dc95cc225f9a
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_728ca464818929cac990dc95cc225f9a))
  :named haseqTm_refine_728ca464818929cac990dc95cc225f9a))
; haseq for Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u1 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named haseqTm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
; haseq for Tm_refine_e3cf51c9a96739ff8fc85c225f71235c
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_e3cf51c9a96739ff8fc85c225f71235c))
  :named haseqTm_refine_e3cf51c9a96739ff8fc85c225f71235c))
; interpretation_Tm_abs_0444ff17271df881c95e77775022ecee
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(239,27-239,29); use=FStar.Bijection.fsti(239,27-239,29)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_0444ff17271df881c95e77775022ecee @x3 @u4 @u5 @x6 @x7) @x0) @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_0444ff17271df881c95e77775022ecee @x3 @u4 @u5 @x6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_0444ff17271df881c95e77775022ecee))
  :named interpretation_Tm_abs_0444ff17271df881c95e77775022ecee))
; interpretation_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT (Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x3 @u4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
       @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x3 @u4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
        @x1)
       @x2))
    :qid interpretation_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7))
  :named interpretation_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7))
; interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 @x4 (ApplyTT @x5 @x0) @x6))
    :pattern ((ApplyTT (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
  :named interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
; interpretation_Tm_abs_96e32a90a3ce038e9e0436a6c2257362
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u3 @u4 @x5 @x6 @x7) @x0) @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u3 @u4 @x5 @x6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_96e32a90a3ce038e9e0436a6c2257362))
  :named interpretation_Tm_abs_96e32a90a3ce038e9e0436a6c2257362))
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! (and
   ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Injection.injection@tok @u0 @u1))
     :pattern ((FStar.Injection.injection@tok @u0 @u1))
     :qid kinding_FStar.Injection.injection@tok))
   ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Injection.injection@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Injection.injection@tok @u0 @u1) @x2))
     :qid kinding_FStar.Injection.injection@tok.1))
   ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Injection.injection @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Injection.injection @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Injection.injection@tok.2)))
  :named kinding_FStar.Injection.injection@tok))
; kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x0 @u1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x0 @u1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
  :named kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
; kinding_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6))
  :named kinding_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6))
; kinding_Tm_arrow_9454828086f7614330325e8bac8f307e
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(236,45-239,31)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_9454828086f7614330325e8bac8f307e @x0 @u1 @u2 @x3 @x4) (Tm_type @u2))
    :pattern
     ((HasType (Tm_arrow_9454828086f7614330325e8bac8f307e @x0 @u1 @u2 @x3 @x4) (Tm_type @u2)))
    :qid kinding_Tm_arrow_9454828086f7614330325e8bac8f307e))
  :named kinding_Tm_arrow_9454828086f7614330325e8bac8f307e))
; kinding_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac))
  :named kinding_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac))
; kinding_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1))
  :named kinding_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1))
; kinding_Tm_arrow_f5700124ab57f0790c40aa67de02a345
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_type @u2))
    :pattern
     ((HasType
       (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type @u2)))
    :qid kinding_Tm_arrow_f5700124ab57f0790c40aa67de02a345))
  :named kinding_Tm_arrow_f5700124ab57f0790c40aa67de02a345))
; kinding_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fsti(40,23-40,68)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe))
  :named kinding_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Exists @u0 @x1 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u0 @u2 @x3 @x4 @x5)))
     ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
     (exists ((@x6 Term))
      (! (and
        (HasType @x6 @x1)
        ;; def=FStar.Functions.fsti(12,30-12,38); use=FStar.Functions.fsti(12,30-12,38)
        (= (ApplyTT @x4 @x6) @x5))
       :qid l_quant_interp_51057bc8427b60b7b8a0cad60466d275.1)))
    :pattern
     ((Valid
       (Prims.l_Exists @u0 @x1 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u0 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_51057bc8427b60b7b8a0cad60466d275))
  :named l_quant_interp_51057bc8427b60b7b8a0cad60466d275))
; Lemma: FStar.Injection.inverse_lem
;;; Fact-ids: Name FStar.Injection.inverse_lem; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
      (HasType @x5 (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)))
     ;; def=FStar.Injection.fsti(43,19-43,43); use=FStar.Injection.fsti(43,19-43,43)
     (=
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
      @x5))
    :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.Injection.inverse_lem))
  :named lemma_FStar.Injection.inverse_lem))
; Lemma: FStar.Injection.lem_pat
;;; Fact-ids: Name FStar.Injection.lem_pat; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
      (HasType @x5 @x2))
     ;; def=FStar.Injection.fsti(54,10-54,38); use=FStar.Injection.fsti(54,10-54,38)
     (=
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.Injection.__proj__Mkinjection__item__f@tok @u1 @u0)
          (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4))
         @x2)
        (FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
         @x4)
        @x5))
      @x5))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
        @x4)
       @x5))
    :qid lemma_FStar.Injection.lem_pat))
  :named lemma_FStar.Injection.lem_pat))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; Projector equation
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (FStar.Injection.Mkinjection_@f @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Injection.Mkinjection_@f))
  :named proj_equation_FStar.Injection.Mkinjection_@f))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@0 (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@0))
  :named projection_inverse_FStar.Injection.Mkinjection_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@1 (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@1))
  :named projection_inverse_FStar.Injection.Mkinjection_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@a (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@a))
  :named projection_inverse_FStar.Injection.Mkinjection_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@b (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@b))
  :named projection_inverse_FStar.Injection.Mkinjection_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@f (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@f))
  :named projection_inverse_FStar.Injection.Mkinjection_@f))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Injection.Mkinjection_@is_inj (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@is_inj))
  :named projection_inverse_FStar.Injection.Mkinjection_@is_inj))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(238,4-239,31)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3077b6ad9f6b190f18dc52ef51224418 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(238,4-239,31)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u3 @u2) @x4) @x5)
         @x6)
        @x7)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u3 @u2) @x4) @x5)
         @x6)
        @x8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3077b6ad9f6b190f18dc52ef51224418 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_3077b6ad9f6b190f18dc52ef51224418))
  :named refinement_interpretation_Tm_refine_3077b6ad9f6b190f18dc52ef51224418))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(48,2-50,16)
      (= @x4 @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named refinement_interpretation_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
      (= @x3 @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(21,25-21,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5ae787da0a1953691b89797af030520c @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(21,25-21,35)
      (= (ApplyTT @x3 @x4) (ApplyTT @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5ae787da0a1953691b89797af030520c @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5ae787da0a1953691b89797af030520c))
  :named refinement_interpretation_Tm_refine_5ae787da0a1953691b89797af030520c))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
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
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_728ca464818929cac990dc95cc225f9a @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u3 @u4 @u2) @x5) @x6) @x7)
          (FStar.Injection.__proj__Mkinjection__item__f @u4 @u2 @x6 @x7 @x8))
         (FStar.Injection.__proj__Mkinjection__item__f @u3 @u4 @x5 @x6 @x9))
        @x10)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u3 @u4 @u2) @x5) @x6) @x7)
          (FStar.Injection.__proj__Mkinjection__item__f @u4 @u2 @x6 @x7 @x8))
         (FStar.Injection.__proj__Mkinjection__item__f @u3 @u4 @x5 @x6 @x9))
        @x11))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_728ca464818929cac990dc95cc225f9a))
  :named refinement_interpretation_Tm_refine_728ca464818929cac990dc95cc225f9a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fsti(21,6-21,18)
      (Valid
       ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fsti(21,6-21,18)
       (FStar.Functions.in_image @u2 @u3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named refinement_interpretation_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(48,2-50,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(48,2-50,16)
      (=
       (FStar.Injection.inverse_f @u2 @u3 @x4 @x5 @x6 @x7)
       (FStar.Injection.inverse_f @u2 @u3 @x4 @x5 @x6 @x8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_e3cf51c9a96739ff8fc85c225f71235c))
  :named refinement_interpretation_Tm_refine_e3cf51c9a96739ff8fc85c225f71235c))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(238,4-239,31)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_3077b6ad9f6b190f18dc52ef51224418 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_3077b6ad9f6b190f18dc52ef51224418 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3077b6ad9f6b190f18dc52ef51224418))
  :named refinement_kinding_Tm_refine_3077b6ad9f6b190f18dc52ef51224418))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named refinement_kinding_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(21,25-21,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5ae787da0a1953691b89797af030520c @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5ae787da0a1953691b89797af030520c @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5ae787da0a1953691b89797af030520c))
  :named refinement_kinding_Tm_refine_5ae787da0a1953691b89797af030520c))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_728ca464818929cac990dc95cc225f9a))
  :named refinement_kinding_Tm_refine_728ca464818929cac990dc95cc225f9a))
; refinement kinding
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named refinement_kinding_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e3cf51c9a96739ff8fc85c225f71235c))
  :named refinement_kinding_Tm_refine_e3cf51c9a96739ff8fc85c225f71235c))
; subterm ordering
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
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
      (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.injection @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.injection @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Injection.Mkinjection))
  :named subterm_ordering_FStar.Injection.Mkinjection))
; Name-token correspondence
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Injection.__proj__Mkinjection__item__f.1))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1))
    :qid token_correspondence_FStar.Injection.__proj__Mkinjection__item__f))
  :named token_correspondence_FStar.Injection.__proj__Mkinjection__item__f))
; name-token correspondence
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Injection.injection@tok @u0 @u1) @x2) @x3)
     (FStar.Injection.injection @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Injection.injection@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Injection.injection @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Injection.injection@tok))
  :named token_correspondence_FStar.Injection.injection@tok))
; Name-token correspondence
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(40,4-40,13); use=FStar.Injection.fsti(40,4-40,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Injection.fsti(40,4-40,13); use=FStar.Injection.fsti(40,4-40,13)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.inverse_f@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.inverse_f@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.Injection.inverse_f.1))
    :pattern ((FStar.Injection.inverse_f@tok @u0 @u1))
    :qid token_correspondence_FStar.Injection.inverse_f))
  :named token_correspondence_FStar.Injection.inverse_f))
; Name-token correspondence
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
        @x7)
       (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
         @x7))
      :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_FStar.Injection.oo.1))
    :pattern ((FStar.Injection.oo@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.Injection.oo))
  :named token_correspondence_FStar.Injection.oo))
; free var typing
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(236,4-236,11); use=FStar.Bijection.fsti(236,4-236,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.inj_bij @u0 @u1 @x2 @x3 @x4)
      (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Bijection.inj_bij @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.inj_bij))
  :named typing_FStar.Bijection.inj_bij))
; free var typing
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(20,4-20,12); use=FStar.Functions.fsti(20,4-20,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :pattern ((FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.image_of))
  :named typing_FStar.Functions.image_of))
; free var typing
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1))
      (HasType @x5 @x3))
     (HasType (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Functions.in_image))
  :named typing_FStar.Functions.in_image))
; free var typing
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.injection @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
      (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Injection.__proj__Mkinjection__item__f))
  :named typing_FStar.Injection.__proj__Mkinjection__item__f))
; free var typing
;;; Fact-ids: Name FStar.Injection.image_of; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(38,4-38,12); use=FStar.Injection.fsti(38,4-38,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3)))
     (HasType (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :pattern ((FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Injection.image_of))
  :named typing_FStar.Injection.image_of))
; free var typing
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(73,4-73,12); use=FStar.Injection.fsti(73,4-73,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x3 @x4))
      (HasType @x7 (FStar.Injection.op_At_Tilde_Greater @u1 @u2 @x4 @x5)))
     (HasType
      (FStar.Injection.inj_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Injection.op_At_Tilde_Greater @u0 @u2 @x3 @x5)))
    :pattern ((FStar.Injection.inj_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.Injection.inj_comp))
  :named typing_FStar.Injection.inj_comp))
; free var typing
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(47,4-47,11); use=FStar.Injection.fsti(47,4-47,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4)
      (FStar.Injection.op_At_Tilde_Greater
       @u1
       @u0
       (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)
       @x2)))
    :pattern ((FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Injection.inverse))
  :named typing_FStar.Injection.inverse))
; free var typing
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(40,4-40,13); use=FStar.Injection.fsti(40,4-40,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
      (HasType @x5 (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)))
     (HasType (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5) @x2))
    :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Injection.inverse_f))
  :named typing_FStar.Injection.inverse_f))
; free var typing
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u1 @u2))
      (HasType @x7 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u0 @u1)))
     (HasType
      (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x5 @u0 @u2)))
    :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.Injection.oo))
  :named typing_FStar.Injection.oo))
; free var typing
;;; Fact-ids: Name FStar.Injection.op_At_Tilde_Greater; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(26,6-26,9); use=FStar.Injection.fsti(26,6-26,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
    :qid typing_FStar.Injection.op_At_Tilde_Greater))
  :named typing_FStar.Injection.op_At_Tilde_Greater))
; free var typing
;;; Fact-ids: Name FStar.Tactics.Easy.easy; Namespace FStar.Tactics.Easy
(assert
 (! ;; def=FStar.Tactics.Easy.fsti(27,4-27,8); use=FStar.Tactics.Easy.fsti(27,4-27,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Tactics.Easy.easy @u0 @x1 @x2) @x1))
    :pattern ((FStar.Tactics.Easy.easy @u0 @x1 @x2))
    :qid typing_FStar.Tactics.Easy.easy))
  :named typing_FStar.Tactics.Easy.easy))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.l_Exists; Namespace Prims
(assert
 (! ;; def=Prims.fst(477,11-477,19); use=Prims.fst(477,11-477,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Exists @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Exists @u0 @x1 @x2))
    :qid typing_Prims.l_Exists))
  :named typing_Prims.l_Exists))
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
; typing_Tm_abs_0444ff17271df881c95e77775022ecee
;;; Fact-ids: Name FStar.Bijection.inj_bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(239,27-239,29); use=FStar.Bijection.fsti(239,27-239,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_0444ff17271df881c95e77775022ecee @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_9454828086f7614330325e8bac8f307e @x0 @u1 @u2 @x3 @x4))
    :pattern ((Tm_abs_0444ff17271df881c95e77775022ecee @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_0444ff17271df881c95e77775022ecee))
  :named typing_Tm_abs_0444ff17271df881c95e77775022ecee))
; typing_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :pattern ((Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7))
  :named typing_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7))
; typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
  :named typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
; typing_Tm_abs_96e32a90a3ce038e9e0436a6c2257362
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u0 @u1 @x2 @x3 @x4)
     (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u0 @u1 @x2 @x3 @x4))
    :pattern ((Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_96e32a90a3ce038e9e0436a6c2257362))
  :named typing_Tm_abs_96e32a90a3ce038e9e0436a6c2257362))
(push) ;; push{1
; universe local constant
(declare-fun uu___161 () Universe)
; universe local constant
(declare-fun uu___162 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_51e049f03ac7cff92cda971797247687 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(29,26-29,48); use=FStar.Enumerable.fst(42,6-42,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_51e049f03ac7cff92cda971797247687 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_51e049f03ac7cff92cda971797247687 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_51e049f03ac7cff92cda971797247687))
  :named refinement_kinding_Tm_refine_51e049f03ac7cff92cda971797247687))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(29,26-29,48); use=FStar.Enumerable.fst(42,6-42,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_51e049f03ac7cff92cda971797247687 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Enumerable.fst(29,39-29,46); use=FStar.Enumerable.fst(42,6-42,27)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Enumerable.cardinal @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_51e049f03ac7cff92cda971797247687 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_51e049f03ac7cff92cda971797247687))
  :named refinement_interpretation_Tm_refine_51e049f03ac7cff92cda971797247687))
; haseq for Tm_refine_51e049f03ac7cff92cda971797247687
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(29,26-29,48); use=FStar.Enumerable.fst(42,6-42,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_51e049f03ac7cff92cda971797247687 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_51e049f03ac7cff92cda971797247687 @u0 @x1 @x2))))
    :qid haseqTm_refine_51e049f03ac7cff92cda971797247687))
  :named haseqTm_refine_51e049f03ac7cff92cda971797247687))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_a09cb8ce0d60eca7ea21e151bb0e6f70))
  :named @kick_partial_app_a09cb8ce0d60eca7ea21e151bb0e6f70))

; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (d1: FStar.Enumerable.enumerable a)
;   (d2: FStar.Enumerable.enumerable b)
;   (inj: FStar.Injection.injection a b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Enumerable.cardinal a <= FStar.Enumerable.cardinal b ==> p pure_result) ==>
;     (forall (b:
;         FStar.Injection.injection (FStar.Fin.fin (FStar.Enumerable.cardinal a))
;           (FStar.Fin.fin (FStar.Enumerable.cardinal b))).
;         FStar.Injection.inj_comp (FStar.Injection.inj_comp (FStar.Bijection.inj_bij (FStar.Bijection.bij_sym
;                       d1.bij))
;               inj)
;           (FStar.Bijection.inj_bij d2.bij) ==
;         b ==>
;         (forall (any_result: Prims.bool).
;             FStar.Enumerable.cardinal a > FStar.Enumerable.cardinal b == any_result ==>
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;                 (FStar.Enumerable.cardinal a > FStar.Enumerable.cardinal b == true ==>
;                   (forall (any_result: Prims.nat).
;                       FStar.Enumerable.cardinal a == any_result ==>
;                       (forall (any_result: Prims.nat).
;                           FStar.Enumerable.cardinal b == any_result ==>
;                           FStar.Enumerable.cardinal b < FStar.Enumerable.cardinal a /\
;                           (forall (return_val: n2: Prims.nat{n2 < FStar.Enumerable.cardinal a}).
;                               return_val == FStar.Enumerable.cardinal b ==>
;                               FStar.Enumerable.cardinal b == return_val ==>
;                               (forall (pure_result: Prims.unit).
;                                   (exists (x: FStar.Fin.fin (FStar.Enumerable.cardinal a))
;                                       (y: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                                       x <> y /\ b.f x == b.f y) ==>
;                                   k pure_result))))) /\
;                 (~(FStar.Enumerable.cardinal a > FStar.Enumerable.cardinal b = true) ==>
;                   (forall (b: Prims.bool).
;                       FStar.Enumerable.cardinal a > FStar.Enumerable.cardinal b == b ==>
;                       (forall (any_result: Prims.unit). k any_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let injection_implies_lte_cardinal’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___161))
       (HasType @x1 (Tm_type uu___162))
       (HasType @x2 (FStar.Enumerable.enumerable uu___161 @x0))
       (HasType @x3 (FStar.Enumerable.enumerable uu___162 @x1))
       (HasType @x4 (FStar.Injection.injection uu___161 uu___162 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(38,3-42,66)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Enumerable.fst(37,10-37,42); use=FStar.Enumerable.fst(38,3-42,66)
              (or
               label_2
               ;; def=FStar.Enumerable.fst(37,10-37,42); use=FStar.Enumerable.fst(38,3-42,66)
               (<=
                (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___161 @x0 @x2))
                (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___162 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(38,3-42,66)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(38,3-42,66)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(38,3-42,66)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(38,3-42,66)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(38,3-42,66)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (FStar.Injection.injection
               U_zero
               U_zero
               (FStar.Fin.fin (FStar.Enumerable.cardinal uu___161 @x0 @x2))
               (FStar.Fin.fin (FStar.Enumerable.cardinal uu___162 @x1 @x3))))
             ;; def=FStar.Enumerable.fst(38,8-39,71); use=FStar.Enumerable.fst(38,8-39,71)
             (=
              (FStar.Injection.inj_comp
               U_zero
               uu___162
               U_zero
               (FStar.Fin.fin
                (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___161 @x0 @x2))
               @x1
               (FStar.Fin.fin
                (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___162 @x1 @x3))
               (FStar.Injection.inj_comp
                U_zero
                uu___161
                uu___162
                (FStar.Fin.fin
                 (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___161 @x0 @x2))
                @x0
                @x1
                (FStar.Bijection.inj_bij
                 U_zero
                 uu___161
                 (FStar.Fin.fin
                  (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___161 @x0 @x2))
                 @x0
                 (FStar.Bijection.bij_sym
                  uu___161
                  U_zero
                  @x0
                  (FStar.Fin.fin
                   (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___161 @x0 @x2))
                  (FStar.Enumerable.__proj__Mkenumerable__item__bij uu___161 @x0 @x2)))
                @x4)
               (FStar.Bijection.inj_bij
                uu___162
                U_zero
                @x1
                (FStar.Fin.fin
                 (FStar.Enumerable.__proj__Mkenumerable__item___cardinal uu___162 @x1 @x3))
                (FStar.Enumerable.__proj__Mkenumerable__item__bij uu___162 @x1 @x3)))
              @x6))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(38,3-42,66)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.bool)
                ;; def=FStar.Enumerable.fst(41,7-41,36); use=FStar.Enumerable.fst(41,7-41,36)
                (=
                 (Prims.op_GreaterThan
                  (FStar.Enumerable.cardinal uu___161 @x0 @x2)
                  (FStar.Enumerable.cardinal uu___162 @x1 @x3))
                 @x7))
               ;; def=Prims.fst(368,4-368,99); use=FStar.Enumerable.fst(38,3-42,66)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(368,4-368,99); use=FStar.Enumerable.fst(38,3-42,66)
                   (forall ((@x9 Term))
                    (! (implies
                      ;; def=Prims.fst(368,75-368,81); use=FStar.Enumerable.fst(38,3-42,66)
                      (Valid
                       ;; def=Prims.fst(368,75-368,81); use=FStar.Enumerable.fst(38,3-42,66)
                       (ApplyTT @x5 @x9))
                      ;; def=Prims.fst(368,86-368,89); use=FStar.Enumerable.fst(38,3-42,66)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Enumerable.fst(38,3-42,66)
                       (ApplyTT @x8 @x9)))
                     :weight 0
                     :pattern ((ApplyTT @x8 @x9))
                     :qid @query.6)))
                  ;; def=Prims.fst(355,2-355,39); use=FStar.Enumerable.fst(38,3-42,66)
                  (and
                   (implies
                    ;; def=FStar.Enumerable.fst(41,7-41,36); use=FStar.Enumerable.fst(41,7-41,36)
                    (=
                     (Prims.op_GreaterThan
                      (FStar.Enumerable.cardinal uu___161 @x0 @x2)
                      (FStar.Enumerable.cardinal uu___162 @x1 @x3))
                     (BoxBool true))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(38,3-42,66)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 Prims.nat)
                        ;; def=FStar.Enumerable.fst(29,27-42,43); use=FStar.Enumerable.fst(38,3-42,66)
                        (= (FStar.Enumerable.cardinal uu___161 @x0 @x2) @x9))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(38,3-42,66)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType @x10 Prims.nat)
                           ;; def=FStar.Enumerable.fst(29,26-42,59); use=FStar.Enumerable.fst(42,6-42,59)
                           (= (FStar.Enumerable.cardinal uu___162 @x1 @x3) @x10))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(38,3-42,66)
                          (and
                           ;; def=FStar.Enumerable.fst(29,39-29,46); use=FStar.Enumerable.fst(42,44-42,59)
                           (or
                            label_3
                            ;; def=FStar.Enumerable.fst(29,39-29,46); use=FStar.Enumerable.fst(42,44-42,59)
                            (<
                             (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___162 @x1 @x3))
                             (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___161 @x0 @x2))))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.Enumerable.fst(38,3-42,66)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType
                                @x11
                                (Tm_refine_51e049f03ac7cff92cda971797247687 uu___161 @x0 @x2))
                               ;; def=Prims.fst(322,26-322,41); use=FStar.Enumerable.fst(38,3-42,66)
                               (= @x11 (FStar.Enumerable.cardinal uu___162 @x1 @x3))
                               ;; def=FStar.Enumerable.fst(29,30-42,59); use=FStar.Enumerable.fst(38,3-42,66)
                               (= (FStar.Enumerable.cardinal uu___162 @x1 @x3) @x11))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(42,6-42,27)
                              (forall ((@x12 Term))
                               (! (implies
                                 (and
                                  (HasType @x12 Prims.unit)
                                  ;; def=FStar.Enumerable.fst(31,10-31,55); use=FStar.Enumerable.fst(42,6-42,27)
                                  (exists ((@x13 Term) (@x14 Term))
                                   (! (and
                                     (HasType
                                      @x13
                                      (FStar.Fin.fin (FStar.Enumerable.cardinal uu___161 @x0 @x2)))
                                     (HasType
                                      @x14
                                      (FStar.Fin.fin (FStar.Enumerable.cardinal uu___161 @x0 @x2)))
                                     ;; def=FStar.Enumerable.fst(31,34-31,40); use=FStar.Enumerable.fst(42,6-42,27)
                                     (not (= @x13 @x14))
                                     ;; def=FStar.Enumerable.fst(31,44-31,54); use=FStar.Enumerable.fst(42,6-42,27)
                                     (=
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Injection.__proj__Mkinjection__item__f@tok
                                           U_zero
                                           U_zero)
                                          (FStar.Fin.fin
                                           (FStar.Enumerable.cardinal uu___161 @x0 @x2)))
                                         (FStar.Fin.fin (FStar.Enumerable.cardinal uu___162 @x1 @x3)))
                                        @x6)
                                       @x13)
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Injection.__proj__Mkinjection__item__f@tok
                                           U_zero
                                           U_zero)
                                          (FStar.Fin.fin
                                           (FStar.Enumerable.cardinal uu___161 @x0 @x2)))
                                         (FStar.Fin.fin (FStar.Enumerable.cardinal uu___162 @x1 @x3)))
                                        @x6)
                                       @x14)))
                                    :qid @query.11)))
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(42,6-42,27)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(42,6-42,27)
                                  (ApplyTT @x8 @x12)))
                                :qid @query.10)))
                             :qid @query.9))))
                         :qid @query.8)))
                      :qid @query.7)))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.Enumerable.fst(38,3-42,66)
                    (not
                     ;; def=FStar.Enumerable.fst(41,7-41,36); use=FStar.Enumerable.fst(41,7-41,36)
                     (=
                      (Prims.op_GreaterThan
                       (FStar.Enumerable.cardinal uu___161 @x0 @x2)
                       (FStar.Enumerable.cardinal uu___162 @x1 @x3))
                      (BoxBool true)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(38,3-42,66)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 Prims.bool)
                        ;; def=FStar.Enumerable.fst(41,4-42,66); use=FStar.Enumerable.fst(41,4-42,66)
                        (=
                         (Prims.op_GreaterThan
                          (FStar.Enumerable.cardinal uu___161 @x0 @x2)
                          (FStar.Enumerable.cardinal uu___162 @x1 @x3))
                         @x9))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(38,3-42,66)
                       (forall ((@x10 Term))
                        (! (implies
                          (HasType @x10 Prims.unit)
                          ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(38,3-42,66)
                          (Valid
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(38,3-42,66)
                           (ApplyTT @x8 @x10)))
                         :qid @query.13)))
                      :qid @query.12)))))
                 :qid @query.5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Enumerable.injection_implies_lte_cardinal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.in_ (Universe Term Term) Term)
(declare-fun FStar.Fin.pigeonhole (Term Term) Term)
(declare-fun FStar.Fin.under (Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.init_ghost (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
; i: Prims.nat{i < len} -> Prims.GTot a
(declare-fun Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 (Term Term Universe) Term)
(declare-fun Tm_refine_03436d9988ec9077ee9c79c3f9445e38 (Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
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
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Equation for FStar.Fin.in_
;;; Fact-ids: Name FStar.Fin.in_; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(58,4-58,7); use=FStar.Fin.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Fin.in_ @u0 @x1 @x2) (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
    :pattern ((FStar.Fin.in_ @u0 @x1 @x2))
    :qid equation_FStar.Fin.in_))
  :named equation_FStar.Fin.in_))
; Equation for FStar.Fin.under
;;; Fact-ids: Name FStar.Fin.under; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(46,4-46,9); use=FStar.Fin.fsti(46,4-46,9)
  (forall ((@x0 Term))
   (! (= (FStar.Fin.under @x0) (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
    :pattern ((FStar.Fin.under @x0))
    :qid equation_FStar.Fin.under))
  :named equation_FStar.Fin.under))
; haseq for Tm_refine_03436d9988ec9077ee9c79c3f9445e38
;;; Fact-ids: Name FStar.Fin.pigeonhole; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fsti(73,11-73,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1))))
    :qid haseqTm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named haseqTm_refine_03436d9988ec9077ee9c79c3f9445e38))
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
; kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102
;;; Fact-ids: Name FStar.Seq.Base.init_aux_ghost; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(41,29-41,92); use=FStar.Seq.Base.fsti(41,75-41,102)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
  :named kinding_Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; refinement_interpretation
;;; Fact-ids: Name FStar.Fin.pigeonhole; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fsti(73,11-73,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)))
      (let ((@lb4 @x1))
       ;; def=FStar.Fin.fsti(75,32-75,70); use=FStar.Fin.fsti(75,32-75,70)
       (and
        ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Fin.fsti(75,32-75,39)
        (<
         (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
        ;; def=FStar.Fin.fsti(75,43-75,70); use=FStar.Fin.fsti(75,43-75,70)
        (=
         (FStar.Seq.Base.index
          U_zero
          (FStar.Fin.under @x2)
          @x3
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (FStar.Seq.Base.index
          U_zero
          (FStar.Fin.under @x2)
          @x3
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named refinement_interpretation_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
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
; refinement kinding
;;; Fact-ids: Name FStar.Fin.pigeonhole; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fsti(73,11-73,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1) (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1) (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named refinement_kinding_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; free var typing
;;; Fact-ids: Name FStar.Fin.in_; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(58,4-58,7); use=FStar.Fin.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Fin.in_ @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Fin.in_ @u0 @x1 @x2))
    :qid typing_FStar.Fin.in_))
  :named typing_FStar.Fin.in_))
; free var typing
;;; Fact-ids: Name FStar.Fin.pigeonhole; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(72,4-72,14); use=FStar.Fin.fsti(72,4-72,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fsti(74,16-74,30)
      (>
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.Fin.under @x0) @x1))
       (BoxInt_proj_0 @x0))
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x0))))
     (HasType (FStar.Fin.pigeonhole @x0 @x1) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1)))
    :pattern ((FStar.Fin.pigeonhole @x0 @x1))
    :qid typing_FStar.Fin.pigeonhole))
  :named typing_FStar.Fin.pigeonhole))
; free var typing
;;; Fact-ids: Name FStar.Fin.under; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(46,4-46,9); use=FStar.Fin.fsti(46,4-46,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.Fin.under @x0) (Tm_type U_zero)))
    :pattern ((FStar.Fin.under @x0))
    :qid typing_FStar.Fin.under))
  :named typing_FStar.Fin.under))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___799 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_366dd5eea59798de0061f36e969bf9e7 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(46,2-46,98); use=FStar.Enumerable.fst(46,2-46,98)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_366dd5eea59798de0061f36e969bf9e7))
  :named refinement_kinding_Tm_refine_366dd5eea59798de0061f36e969bf9e7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(46,2-46,98); use=FStar.Enumerable.fst(46,2-46,98)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Enumerable.fst(46,18-46,96); use=FStar.Enumerable.fst(46,18-46,96)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Fin.fin (FStar.Seq.Base.length @u2 @x3 @x1)))
          (HasType @x5 (FStar.Fin.fin (FStar.Seq.Base.length @u2 @x3 @x1)))
          ;; def=FStar.Enumerable.fst(46,53-46,59); use=FStar.Enumerable.fst(46,53-46,59)
          (not (= @x4 @x5)))
         ;; def=FStar.Enumerable.fst(46,64-46,95); use=FStar.Enumerable.fst(46,64-46,95)
         (not
          ;; def=FStar.Enumerable.fst(46,64-46,95); use=FStar.Enumerable.fst(46,64-46,95)
          (= (FStar.Seq.Base.index @u2 @x3 @x1 @x4) (FStar.Seq.Base.index @u2 @x3 @x1 @x5))))
        :qid refinement_interpretation_Tm_refine_366dd5eea59798de0061f36e969bf9e7.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_366dd5eea59798de0061f36e969bf9e7))
  :named refinement_interpretation_Tm_refine_366dd5eea59798de0061f36e969bf9e7))
; haseq for Tm_refine_366dd5eea59798de0061f36e969bf9e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(46,2-46,98); use=FStar.Enumerable.fst(46,2-46,98)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u0 @x1))))
    :qid haseqTm_refine_366dd5eea59798de0061f36e969bf9e7))
  :named haseqTm_refine_366dd5eea59798de0061f36e969bf9e7))

; i: nat{i < Seq.Base.length s} -> Prims.GTot (fin (cardinal a))
(declare-fun Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 (Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(53,19-53,46); use=FStar.Enumerable.fst(53,19-53,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2))
  :named kinding_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(53,19-53,46); use=FStar.Enumerable.fst(53,19-53,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 @u2 @x3 @x4 @x5)))
    :qid FStar.Enumerable_pre_typing_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2))
  :named FStar.Enumerable_pre_typing_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2))
; interpretation_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(53,19-53,46); use=FStar.Enumerable.fst(53,19-53,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 @u1 @x2 @x3 @x4))
     ;; def=FStar.Enumerable.fst(53,19-53,46); use=FStar.Enumerable.fst(53,19-53,56)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u1 @x2 @x3))
        (HasType (ApplyTT @x0 @x5) (FStar.Fin.fin (FStar.Enumerable.cardinal @u1 @x2 @x4))))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.Enumerable_interpretation_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 @u1 @x2 @x3 @x4)))
    :qid FStar.Enumerable_interpretation_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2))
  :named FStar.Enumerable_interpretation_Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2))






(declare-fun Tm_abs_cfc5de11107a5abe564a728579e62936 (Universe Term Term Term) Term)
; typing_Tm_abs_cfc5de11107a5abe564a728579e62936
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(53,50-53,72); use=FStar.Enumerable.fst(53,50-53,72)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_cfc5de11107a5abe564a728579e62936 @u0 @x1 @x2 @x3)
     (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_cfc5de11107a5abe564a728579e62936 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_cfc5de11107a5abe564a728579e62936))
  :named typing_Tm_abs_cfc5de11107a5abe564a728579e62936))
; interpretation_Tm_abs_cfc5de11107a5abe564a728579e62936
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(53,50-53,72); use=FStar.Enumerable.fst(53,50-53,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_cfc5de11107a5abe564a728579e62936 @u1 @x2 @x3 @x4) @x0)
     (FStar.Enumerable.to_nat @u1 @x2 @x4 (FStar.Seq.Base.index @u1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_cfc5de11107a5abe564a728579e62936 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_cfc5de11107a5abe564a728579e62936))
  :named interpretation_Tm_abs_cfc5de11107a5abe564a728579e62936))
; Encoding query formula : forall (a: Type)
;   (d: FStar.Enumerable.enumerable a)
;   (s:
;   FStar.Seq.Base.seq a
;     { forall (x: FStar.Fin.fin (FStar.Seq.Base.length s))
;         (y: FStar.Fin.fin (FStar.Seq.Base.length s)).
;         x <> y ==> ~(FStar.Seq.Base.index s x == FStar.Seq.Base.index s y) }).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Seq.Base.length s > FStar.Enumerable.cardinal a ==>
;     (forall (any_result: Prims.nat).
;         FStar.Enumerable.cardinal a == any_result ==>
;         (forall (k: Prims.pure_post Prims.unit).
;             (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;             (any_result = 0 == true ==>
;               0 < FStar.Seq.Base.length s /\
;               (forall (any_result: Prims.int).
;                   0 == any_result ==>
;                   (forall (any_result: a).
;                       FStar.Seq.Base.index s 0 == any_result ==>
;                       (forall (any_result: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                           FStar.Enumerable.to_nat (FStar.Seq.Base.index s 0) == any_result ==>
;                           (forall (any_result: Prims.unit). k any_result))))) /\
;             (~(any_result = 0 = true) ==>
;               (forall (b: Prims.bool).
;                   any_result = 0 == b ==>
;                   (forall (b:
;                       (i: Prims.nat{i < FStar.Seq.Base.length s}
;                           -> Prims.GTot (FStar.Fin.fin (FStar.Enumerable.cardinal a)))).
;                       (fun i -> FStar.Enumerable.to_nat (FStar.Seq.Base.index s i)) == b ==>
;                       (forall (i: Prims.nat{i < FStar.Seq.Base.length s}) (k: Prims.int).
;                           0 <= k /\ k < FStar.Enumerable.cardinal a ==> k >= 0 /\ k < any_result) /\
;                       (forall (any_result:
;                           (i: Prims.nat{i < FStar.Seq.Base.length s}
;                               -> Prims.GTot (FStar.Fin.fin (FStar.Enumerable.cardinal a)))).
;                           b == any_result ==>
;                           (forall (any_result: FStar.Seq.Base.seq (FStar.Fin.under any_result)).
;                               FStar.Seq.Base.init_ghost (FStar.Seq.Base.length s) b == any_result ==>
;                               (forall (pure_result: Prims.unit).
;                                   FStar.Seq.Base.length (FStar.Seq.Base.init_ghost (FStar.Seq.Base.length
;                                             s)
;                                         b) =
;                                   FStar.Seq.Base.length s ==>
;                                   FStar.Seq.Base.length any_result == FStar.Seq.Base.length s /\
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.Seq.Base.length any_result == FStar.Seq.Base.length s ==>
;                                       FStar.Seq.Base.length any_result > any_result /\
;                                       (forall (pure_result:
;                                           FStar.Fin.in_ any_result & FStar.Fin.in_ any_result).
;                                           (let i1, i2 = pure_result in
;                                             i1 < i2 /\
;                                             FStar.Seq.Base.index any_result i1 =
;                                             FStar.Seq.Base.index any_result i2) ==>
;                                           FStar.Fin.pigeonhole any_result == pure_result ==>
;                                           (forall (b: FStar.Fin.in_ any_result)
;                                               (b: FStar.Fin.in_ any_result).
;                                               pure_result == (b, b) ==>
;                                               (forall (any_result: Prims.unit). k any_result))))))))
;               ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let distinct_seq_greater_than_cardinal_impossible’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___799))
       (HasType @x1 (FStar.Enumerable.enumerable uu___799 @x0))
       (HasType @x2 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 uu___799 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Enumerable.fst(48,14-48,42); use=FStar.Enumerable.fst(50,3-59,5)
          (>
           (BoxInt_proj_0 (FStar.Seq.Base.length uu___799 @x0 @x2))
           (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___799 @x0 @x1))))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.nat)
             ;; def=FStar.Enumerable.fst(50,8-50,25); use=FStar.Enumerable.fst(50,8-50,25)
             (= (FStar.Enumerable.cardinal uu___799 @x0 @x1) @x4))
            ;; def=Prims.fst(368,4-368,99); use=FStar.Enumerable.fst(50,3-59,5)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                ;; def=Prims.fst(368,4-368,99); use=FStar.Enumerable.fst(50,3-59,5)
                (forall ((@x6 Term))
                 (! (implies
                   ;; def=Prims.fst(368,75-368,81); use=FStar.Enumerable.fst(50,3-59,5)
                   (or
                    label_1
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Enumerable.fst(50,3-59,5)
                    (Valid
                     ;; def=Prims.fst(368,75-368,81); use=FStar.Enumerable.fst(50,3-59,5)
                     (ApplyTT @x3 @x6)))
                   ;; def=Prims.fst(368,86-368,89); use=FStar.Enumerable.fst(50,3-59,5)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Enumerable.fst(50,3-59,5)
                    (ApplyTT @x5 @x6)))
                  :weight 0
                  :pattern ((ApplyTT @x5 @x6))
                  :qid @query.4)))
               ;; def=Prims.fst(355,2-355,39); use=FStar.Enumerable.fst(50,3-59,5)
               (and
                (implies
                 ;; def=FStar.Enumerable.fst(51,7-51,12); use=FStar.Enumerable.fst(51,7-51,12)
                 (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) (BoxBool true))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(50,3-59,5)
                 (and
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(51,46-51,47)
                  (or
                   label_2
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(51,46-51,47)
                   (<
                    (BoxInt_proj_0 (BoxInt 0))
                    (BoxInt_proj_0 (FStar.Seq.Base.length uu___799 @x0 @x2))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.int)
                      ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Enumerable.fst(50,3-59,5)
                      (= (BoxInt 0) @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 @x0)
                         ;; def=FStar.Enumerable.fsti(17,45-17,46); use=FStar.Enumerable.fst(50,3-59,5)
                         (= (FStar.Seq.Base.index uu___799 @x0 @x2 (BoxInt 0)) @x7))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType
                             @x8
                             (FStar.Fin.fin (FStar.Enumerable.cardinal uu___799 @x0 @x1)))
                            ;; def=FStar.Enumerable.fst(51,22-51,48); use=FStar.Enumerable.fst(51,22-51,48)
                            (=
                             (FStar.Enumerable.to_nat
                              uu___799
                              @x0
                              @x1
                              (FStar.Seq.Base.index uu___799 @x0 @x2 (BoxInt 0)))
                             @x8))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType @x9 Prims.unit)
                              ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                              (Valid
                               ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                               (ApplyTT @x5 @x9)))
                             :qid @query.8)))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5))))
                (implies
                 ;; def=Prims.fst(355,19-355,21); use=FStar.Enumerable.fst(50,3-59,5)
                 (not
                  ;; def=FStar.Enumerable.fst(51,7-51,12); use=FStar.Enumerable.fst(51,7-51,12)
                  (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) (BoxBool true)))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(50,3-59,5)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.bool)
                     ;; def=FStar.Enumerable.fst(51,7-59,5); use=FStar.Enumerable.fst(51,7-59,5)
                     (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) @x6))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(50,3-59,5)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType
                         @x7
                         (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 uu___799 @x0 @x2 @x1))
                        ;; def=FStar.Enumerable.fst(53,10-53,72); use=FStar.Enumerable.fst(53,10-53,72)
                        (= (Tm_abs_cfc5de11107a5abe564a728579e62936 uu___799 @x0 @x2 @x1) @x7))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(50,3-59,5)
                       (and
                        ;; def=FStar.Enumerable.fst(54,75-54,76); use=FStar.Enumerable.fst(54,75-54,76)
                        (forall ((@x8 Term) (@x9 Term))
                         (! (implies
                           (and
                            (HasType
                             @x8
                             (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___799 @x0 @x2))
                            (HasType @x9 Prims.int)
                            ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(54,75-54,76)
                            (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x9))
                            ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(54,75-54,76)
                            (<
                             (BoxInt_proj_0 @x9)
                             (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___799 @x0 @x1))))
                           ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Enumerable.fst(54,75-54,76)
                           (and
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(54,75-54,76)
                            (or
                             label_3
                             ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(54,75-54,76)
                             (>= (BoxInt_proj_0 @x9) (BoxInt_proj_0 (BoxInt 0))))
                            ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Enumerable.fst(54,75-54,76)
                            (or
                             label_4
                             ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Enumerable.fst(54,75-54,76)
                             (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 @x4)))))
                          :qid @query.11))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType
                             @x8
                             (Tm_ghost_arrow_611b3ed1ad990a6d904163ecc984c0e2 uu___799 @x0 @x2 @x1))
                            ;; def=FStar.Seq.Base.fsti(44,60-44,68); use=FStar.Enumerable.fst(50,3-59,5)
                            (= @x7 @x8))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x4)))
                               ;; def=FStar.Enumerable.fst(54,10-54,76); use=FStar.Enumerable.fst(54,10-54,76)
                               (=
                                (FStar.Seq.Base.init_ghost
                                 U_zero
                                 (FStar.Fin.under @x4)
                                 (FStar.Seq.Base.length uu___799 @x0 @x2)
                                 @x7)
                                @x9))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(55,10-55,30)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.unit)
                                  ;; def=FStar.Seq.Base.fsti(109,11-109,47); use=FStar.Enumerable.fst(55,10-55,30)
                                  (=
                                   (FStar.Seq.Base.length
                                    U_zero
                                    (FStar.Fin.fin (FStar.Enumerable.cardinal uu___799 @x0 @x1))
                                    (FStar.Seq.Base.init_ghost
                                     U_zero
                                     (FStar.Fin.fin (FStar.Enumerable.cardinal uu___799 @x0 @x1))
                                     (FStar.Seq.Base.length uu___799 @x0 @x2)
                                     @x7))
                                   (FStar.Seq.Base.length uu___799 @x0 @x2)))
                                 ;; def=Prims.fst(409,29-409,97); use=FStar.Enumerable.fst(56,6-56,12)
                                 (and
                                  ;; def=FStar.Enumerable.fst(56,13-56,44); use=FStar.Enumerable.fst(56,6-56,12)
                                  (or
                                   label_5
                                   ;; def=FStar.Enumerable.fst(56,13-56,44); use=FStar.Enumerable.fst(56,6-56,12)
                                   (=
                                    (FStar.Seq.Base.length U_zero (FStar.Fin.under @x4) @x9)
                                    (FStar.Seq.Base.length uu___799 @x0 @x2)))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(56,6-56,12)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.unit)
                                      ;; def=FStar.Enumerable.fst(56,13-56,44); use=FStar.Enumerable.fst(56,6-56,12)
                                      (=
                                       (FStar.Seq.Base.length U_zero (FStar.Fin.under @x4) @x9)
                                       (FStar.Seq.Base.length uu___799 @x0 @x2)))
                                     ;; def=Prims.fst(409,29-409,97); use=FStar.Enumerable.fst(57,29-57,39)
                                     (and
                                      ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Enumerable.fst(57,29-57,39)
                                      (or
                                       label_6
                                       ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Enumerable.fst(57,29-57,39)
                                       (>
                                        (BoxInt_proj_0
                                         (FStar.Seq.Base.length U_zero (FStar.Fin.under @x4) @x9))
                                        (BoxInt_proj_0 @x4)))
                                      ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(57,29-57,39)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x12
                                           (FStar.Pervasives.Native.tuple2
                                            U_zero
                                            U_zero
                                            (FStar.Fin.in_ U_zero (FStar.Fin.under @x4) @x9)
                                            (FStar.Fin.in_ U_zero (FStar.Fin.under @x4) @x9)))
                                          (let ((@lb13 @x12))
                                           ;; def=FStar.Fin.fsti(75,32-75,70); use=FStar.Enumerable.fst(57,29-57,39)
                                           (and
                                            ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Enumerable.fst(57,29-57,39)
                                            (<
                                             (BoxInt_proj_0
                                              (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
                                             (BoxInt_proj_0
                                              (FStar.Pervasives.Native.Mktuple2_@_2 @lb13)))
                                            ;; def=FStar.Fin.fsti(75,43-75,70); use=FStar.Enumerable.fst(57,29-57,39)
                                            (=
                                             (FStar.Seq.Base.index
                                              U_zero
                                              (FStar.Fin.under @x4)
                                              @x9
                                              (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
                                             (FStar.Seq.Base.index
                                              U_zero
                                              (FStar.Fin.under @x4)
                                              @x9
                                              (FStar.Pervasives.Native.Mktuple2_@_2 @lb13)))))
                                          ;; def=FStar.Enumerable.fst(57,10-57,42); use=FStar.Enumerable.fst(57,10-57,42)
                                          (= (FStar.Fin.pigeonhole @x4 @x9) @x12))
                                         ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(50,3-59,5)
                                         (forall ((@x13 Term))
                                          (! (implies
                                            (HasType
                                             @x13
                                             (FStar.Fin.in_ U_zero (FStar.Fin.under @x4) @x9))
                                            ;; def=Prims.fst(381,28-381,49); use=FStar.Enumerable.fst(50,3-59,5)
                                            (forall ((@x14 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x14
                                                 (FStar.Fin.in_ U_zero (FStar.Fin.under @x4) @x9))
                                                ;; def=FStar.Enumerable.fst(57,10-57,16); use=FStar.Enumerable.fst(57,10-57,16)
                                                (=
                                                 @x12
                                                 (FStar.Pervasives.Native.Mktuple2
                                                  U_zero
                                                  U_zero
                                                  (FStar.Fin.in_ U_zero (FStar.Fin.under @x4) @x9)
                                                  (FStar.Fin.in_ U_zero (FStar.Fin.under @x4) @x9)
                                                  @x13
                                                  @x14)))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (HasType @x15 Prims.unit)
                                                  ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                                                  (Valid
                                                   ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                                                   (ApplyTT @x5 @x15)))
                                                 :qid @query.19)))
                                              :qid @query.18)))
                                           :qid @query.17)))
                                        :qid @query.16))))
                                    :qid @query.15))))
                                :qid @query.14)))
                             :qid @query.13)))
                          :qid @query.12))))
                      :qid @query.10)))
                   :qid @query.9)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Enumerable.distinct_seq_greater_than_cardinal_impossible, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___799 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (d: FStar.Enumerable.enumerable a).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (s: FStar.Seq.Base.seq a) (x: FStar.Fin.fin (FStar.Seq.Base.length s)).
;     (* - Could not prove post-condition *)
;     forall (y: FStar.Fin.fin (FStar.Seq.Base.length s)).
;       Prims.hasEq (FStar.Fin.fin (FStar.Seq.Base.length s)) /\
;       (x <> y ==>
;         (0 <= x /\ x < FStar.Seq.Base.length s ==> x >= 0 /\ x < FStar.Seq.Base.length s) /\
;         (forall (any_result: FStar.Fin.fin (FStar.Seq.Base.length s)).
;             x == any_result ==>
;             (forall (any_result: a).
;                 FStar.Seq.Base.index s x == any_result ==>
;                 0 <= y /\ y < FStar.Seq.Base.length s ==> y >= 0 /\ y < FStar.Seq.Base.length s)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let distinct_seq_greater_than_cardinal_impossible’
(push) ;; push{0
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
      (and (HasType @x0 (Tm_type uu___799)) (HasType @x1 (FStar.Enumerable.enumerable uu___799 @x0)))
      ;; def=FStar.Enumerable.fst(50,3-59,5); use=FStar.Enumerable.fst(50,3-59,5)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (FStar.Seq.Base.seq uu___799 @x0))
          (HasType @x3 (FStar.Fin.fin (FStar.Seq.Base.length uu___799 @x0 @x2))))
         ;; def=FStar.Enumerable.fst(46,26-46,95); use=FStar.Enumerable.fst(50,3-59,5)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (FStar.Fin.fin (FStar.Seq.Base.length uu___799 @x0 @x2)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(50,3-59,5)
            (and
             ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(46,53-46,54)
             (or
              label_1
              ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(50,3-59,5)
              (Valid
               ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(50,3-59,5)
               (Prims.hasEq U_zero (FStar.Fin.fin (FStar.Seq.Base.length uu___799 @x0 @x2)))))
             (implies
              ;; def=FStar.Enumerable.fst(46,53-46,59); use=FStar.Enumerable.fst(50,3-59,5)
              (not (= @x3 @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(50,3-59,5)
              (and
               (implies
                ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Enumerable.fst(50,3-59,5)
                (and
                 ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(50,3-59,5)
                 (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
                 ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(50,3-59,5)
                 (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length uu___799 @x0 @x2))))
                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(50,3-59,5)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(46,76-46,77)
                 (or
                  label_2
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(50,3-59,5)
                  (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(46,76-46,77)
                 (or
                  label_3
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(50,3-59,5)
                  (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length uu___799 @x0 @x2))))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.Fin.fin (FStar.Seq.Base.length uu___799 @x0 @x2)))
                   ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Enumerable.fst(50,3-59,5)
                   (= @x3 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(50,3-59,5)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 @x0)
                      ;; def=Prims.fst(160,41-160,42); use=FStar.Enumerable.fst(50,3-59,5)
                      (= (FStar.Seq.Base.index uu___799 @x0 @x2 @x3) @x6)
                      ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(50,3-59,5)
                      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x4))
                      ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(50,3-59,5)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0 (FStar.Seq.Base.length uu___799 @x0 @x2))))
                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(50,3-59,5)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(46,94-46,95)
                      (or
                       label_4
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(50,3-59,5)
                       (>= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(46,94-46,95)
                      (or
                       label_5
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(50,3-59,5)
                       (<
                        (BoxInt_proj_0 @x4)
                        (BoxInt_proj_0 (FStar.Seq.Base.length uu___799 @x0 @x2))))))
                    :qid @query.4)))
                 :qid @query.3))))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Enumerable.distinct_seq_greater_than_cardinal_impossible, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.snoc (Universe Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_not (Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_f1ecc6ab6882a651504f328937700647 () Term)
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
; Equation for FStar.Seq.Properties.snoc
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 @x2 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x3)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.snoc))
  :named equation_FStar.Seq.Properties.snoc))
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; haseq for Tm_refine_f1ecc6ab6882a651504f328937700647
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1ecc6ab6882a651504f328937700647))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f1ecc6ab6882a651504f328937700647))
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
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
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(626,26-626,42); use=FStar.Pervasives.fsti(626,26-626,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff (HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647) false)
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647))
    :qid refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
  :named refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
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
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (HasType Tm_refine_f1ecc6ab6882a651504f328937700647 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f1ecc6ab6882a651504f328937700647))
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
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)) (HasType @x3 @x1))
     (HasType (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.snoc))
  :named typing_FStar.Seq.Properties.snoc))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_disEquality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid typing_Prims.op_disEquality))
  :named typing_Prims.op_disEquality))
(push) ;; push{1
; universe local constant
(declare-fun uu___570 () Universe)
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
(declare-fun Tm_refine_6f772aa792eaed934de93b91c7eed0b5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(61,65-61,110); use=FStar.Enumerable.fst(61,65-61,110)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6f772aa792eaed934de93b91c7eed0b5 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6f772aa792eaed934de93b91c7eed0b5 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6f772aa792eaed934de93b91c7eed0b5))
  :named refinement_kinding_Tm_refine_6f772aa792eaed934de93b91c7eed0b5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(61,65-61,110); use=FStar.Enumerable.fst(61,65-61,110)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f772aa792eaed934de93b91c7eed0b5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Enumerable.fst(61,79-61,108); use=FStar.Enumerable.fst(61,79-61,108)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (FStar.Enumerable.cardinal @u2 @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6f772aa792eaed934de93b91c7eed0b5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6f772aa792eaed934de93b91c7eed0b5))
  :named refinement_interpretation_Tm_refine_6f772aa792eaed934de93b91c7eed0b5))
; haseq for Tm_refine_6f772aa792eaed934de93b91c7eed0b5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(61,65-61,110); use=FStar.Enumerable.fst(61,65-61,110)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6f772aa792eaed934de93b91c7eed0b5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_6f772aa792eaed934de93b91c7eed0b5 @u0 @x1 @x2))))
    :qid haseqTm_refine_6f772aa792eaed934de93b91c7eed0b5))
  :named haseqTm_refine_6f772aa792eaed934de93b91c7eed0b5))
; _: fin (cardinal a) -> Prims.GTot prop
(declare-fun Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 (Universe Term Term) Term)
; kinding_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,25-63,44); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10))
  :named kinding_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,25-63,44); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u2 @x3 @x4)))
    :qid FStar.Enumerable_pre_typing_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10))
  :named FStar.Enumerable_pre_typing_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10))
; interpretation_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,25-63,44); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u1 @x2 @x3))
     (and
      ;; def=FStar.Enumerable.fst(63,25-63,44); use=FStar.Enumerable.fst(65,2-68,3)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Fin.fin (FStar.Enumerable.cardinal @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Enumerable_interpretation_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u1 @x2 @x3)))
    :qid FStar.Enumerable_interpretation_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10))
  :named FStar.Enumerable_interpretation_Tm_arrow_3fecf73c9a5846529a4710ccaa687c10))
(declare-fun Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,12-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17))
  :named refinement_kinding_Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,12-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Enumerable.fst(63,12-63,89); use=FStar.Enumerable.fst(65,2-68,3)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Fin.fin (FStar.Enumerable.cardinal @u2 @x3 @x4)))
          (HasType @x7 (FStar.Fin.fin (FStar.Enumerable.cardinal @u2 @x3 @x4)))
          ;; def=FStar.Enumerable.fst(63,47-63,53); use=FStar.Enumerable.fst(65,2-68,3)
          (not (= @x6 @x7)))
         ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(65,2-68,3)
         (not
          ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(65,2-68,3)
          (= (FStar.Seq.Base.index @u2 @x3 @x5 @x6) (FStar.Seq.Base.index @u2 @x3 @x5 @x7))))
        :qid refinement_interpretation_Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17))
  :named refinement_interpretation_Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17))
; haseq for Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,12-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17))
  :named haseqTm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17))

(declare-fun Tm_abs_ae6157ed10679243ea3db3e4e226f272 (Universe Term Term Term Term) Term)
; typing_Tm_abs_ae6157ed10679243ea3db3e4e226f272
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,19-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_ae6157ed10679243ea3db3e4e226f272 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u0 @x1 @x2))
    :pattern ((Tm_abs_ae6157ed10679243ea3db3e4e226f272 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_ae6157ed10679243ea3db3e4e226f272))
  :named typing_Tm_abs_ae6157ed10679243ea3db3e4e226f272))
; interpretation_Tm_abs_ae6157ed10679243ea3db3e4e226f272
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,19-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_ae6157ed10679243ea3db3e4e226f272 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_disEquality (FStar.Fin.fin (FStar.Enumerable.cardinal @u1 @x2 @x3)) @x4 @x0))
      (Prims.l_not
       (Prims.eq2
        @u1
        @x2
        (FStar.Seq.Base.index @u1 @x2 @x5 @x4)
        (FStar.Seq.Base.index @u1 @x2 @x5 @x0)))))
    :pattern ((ApplyTT (Tm_abs_ae6157ed10679243ea3db3e4e226f272 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_ae6157ed10679243ea3db3e4e226f272))
  :named interpretation_Tm_abs_ae6157ed10679243ea3db3e4e226f272))

(declare-fun Tm_abs_fc846d519807145cf1a67b06a5cb6418 (Universe Term Term Term) Term)
; typing_Tm_abs_fc846d519807145cf1a67b06a5cb6418
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,19-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_fc846d519807145cf1a67b06a5cb6418 @u0 @x1 @x2 @x3)
     (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u0 @x1 @x2))
    :pattern ((Tm_abs_fc846d519807145cf1a67b06a5cb6418 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_fc846d519807145cf1a67b06a5cb6418))
  :named typing_Tm_abs_fc846d519807145cf1a67b06a5cb6418))
; interpretation_Tm_abs_fc846d519807145cf1a67b06a5cb6418
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,19-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_fc846d519807145cf1a67b06a5cb6418 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.Fin.fin (FStar.Enumerable.cardinal @u1 @x2 @x3))
      (Tm_abs_ae6157ed10679243ea3db3e4e226f272 @u1 @x2 @x3 @x0 @x4)))
    :pattern ((ApplyTT (Tm_abs_fc846d519807145cf1a67b06a5cb6418 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_fc846d519807145cf1a67b06a5cb6418))
  :named interpretation_Tm_abs_fc846d519807145cf1a67b06a5cb6418))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,12-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))
       (Tm_abs_fc846d519807145cf1a67b06a5cb6418 @u0 @x1 @x2 @x3)))
     ;; def=FStar.Enumerable.fst(63,12-63,89); use=FStar.Enumerable.fst(65,2-68,3)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x4 (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2)))
         (HasType @x5 (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2)))
         ;; def=FStar.Enumerable.fst(63,47-63,53); use=FStar.Enumerable.fst(65,2-68,3)
         (not (= @x4 @x5)))
        ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(65,2-68,3)
        (not
         ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(65,2-68,3)
         (= (FStar.Seq.Base.index @u0 @x1 @x3 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x5))))
       :qid l_quant_interp_33a84e8a97816eed2ca20ae0e13c251e.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))
        (Tm_abs_fc846d519807145cf1a67b06a5cb6418 @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_33a84e8a97816eed2ca20ae0e13c251e))
  :named l_quant_interp_33a84e8a97816eed2ca20ae0e13c251e))


; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(63,19-63,89); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))
       (Tm_abs_ae6157ed10679243ea3db3e4e226f272 @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Enumerable.fst(63,19-63,89); use=FStar.Enumerable.fst(65,2-68,3)
     (forall ((@x5 Term))
      (! (implies
        (and
         (HasType @x5 (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2)))
         ;; def=FStar.Enumerable.fst(63,47-63,53); use=FStar.Enumerable.fst(65,2-68,3)
         (not (= @x3 @x5)))
        ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(65,2-68,3)
        (not
         ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(65,2-68,3)
         (= (FStar.Seq.Base.index @u0 @x1 @x4 @x3) (FStar.Seq.Base.index @u0 @x1 @x4 @x5))))
       :qid l_quant_interp_2a44576281bd01f44581d7ac1ffa5dfa.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))
        (Tm_abs_ae6157ed10679243ea3db3e4e226f272 @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_2a44576281bd01f44581d7ac1ffa5dfa))
  :named l_quant_interp_2a44576281bd01f44581d7ac1ffa5dfa))



(declare-fun Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2))
  :named refinement_kinding_Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,2-68,3)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (FStar.Fin.fin (FStar.Enumerable.cardinal @u2 @x3 @x4)))
         ;; def=FStar.Enumerable.fst(65,45-65,64); use=FStar.Enumerable.fst(65,2-68,3)
         (not
          ;; def=FStar.Enumerable.fst(65,45-65,64); use=FStar.Enumerable.fst(65,2-68,3)
          (= (FStar.Seq.Base.index @u2 @x3 @x5 @x7) @x6)))
        :qid refinement_interpretation_Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2))
  :named refinement_interpretation_Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2))
; haseq for Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_d9ea7cdbc681d9334ee22868f0d422c2))
  :named haseqTm_refine_d9ea7cdbc681d9334ee22868f0d422c2))
; _: squash (forall (i: fin (cardinal a)). ~(Seq.Base.index s i == n)) -> prop
(declare-fun Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60))
  :named kinding_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.Enumerable_pre_typing_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60))
  :named FStar.Enumerable_pre_typing_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60))
; interpretation_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=FStar.Enumerable.fst(65,2-68,3)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 @u1 @x2 @x3 @x4 @x5))
         (HasType (ApplyTT @x0 @x6) Prims.prop))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Enumerable_interpretation_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.Enumerable_interpretation_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60))
  :named FStar.Enumerable_interpretation_Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60))

(declare-fun Tm_refine_366dd5eea59798de0061f36e969bf9e7 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(46,2-46,98); use=FStar.Enumerable.fst(67,4-67,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_366dd5eea59798de0061f36e969bf9e7))
  :named refinement_kinding_Tm_refine_366dd5eea59798de0061f36e969bf9e7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(46,2-46,98); use=FStar.Enumerable.fst(67,4-67,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Enumerable.fst(46,18-46,96); use=FStar.Enumerable.fst(67,4-67,49)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Fin.fin (FStar.Seq.Base.length @u2 @x3 @x1)))
          (HasType @x5 (FStar.Fin.fin (FStar.Seq.Base.length @u2 @x3 @x1)))
          ;; def=FStar.Enumerable.fst(46,53-46,59); use=FStar.Enumerable.fst(67,4-67,49)
          (not (= @x4 @x5)))
         ;; def=FStar.Enumerable.fst(46,64-46,95); use=FStar.Enumerable.fst(67,4-67,49)
         (not
          ;; def=FStar.Enumerable.fst(46,64-46,95); use=FStar.Enumerable.fst(67,4-67,49)
          (= (FStar.Seq.Base.index @u2 @x3 @x1 @x4) (FStar.Seq.Base.index @u2 @x3 @x1 @x5))))
        :qid refinement_interpretation_Tm_refine_366dd5eea59798de0061f36e969bf9e7.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_366dd5eea59798de0061f36e969bf9e7))
  :named refinement_interpretation_Tm_refine_366dd5eea59798de0061f36e969bf9e7))
; haseq for Tm_refine_366dd5eea59798de0061f36e969bf9e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(46,2-46,98); use=FStar.Enumerable.fst(67,4-67,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 @u0 @x1))))
    :qid haseqTm_refine_366dd5eea59798de0061f36e969bf9e7))
  :named haseqTm_refine_366dd5eea59798de0061f36e969bf9e7))


; _: squash (forall (i: fin (cardinal a)). ~(Seq.Base.index s i == n)) -> squash l_False
(declare-fun Tm_arrow_603c8963987c930c87b384b9f0cbf68e (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_603c8963987c930c87b384b9f0cbf68e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_603c8963987c930c87b384b9f0cbf68e @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_603c8963987c930c87b384b9f0cbf68e @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_603c8963987c930c87b384b9f0cbf68e))
  :named kinding_Tm_arrow_603c8963987c930c87b384b9f0cbf68e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_603c8963987c930c87b384b9f0cbf68e @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_603c8963987c930c87b384b9f0cbf68e @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.Enumerable_pre_typing_Tm_arrow_603c8963987c930c87b384b9f0cbf68e))
  :named FStar.Enumerable_pre_typing_Tm_arrow_603c8963987c930c87b384b9f0cbf68e))
; interpretation_Tm_arrow_603c8963987c930c87b384b9f0cbf68e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_603c8963987c930c87b384b9f0cbf68e @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.Enumerable.fst(65,2-68,3)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 @u1 @x2 @x3 @x4 @x5))
         (HasType (ApplyTT @x0 @x6) Tm_refine_f1ecc6ab6882a651504f328937700647))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Enumerable_interpretation_Tm_arrow_603c8963987c930c87b384b9f0cbf68e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_603c8963987c930c87b384b9f0cbf68e @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.Enumerable_interpretation_Tm_arrow_603c8963987c930c87b384b9f0cbf68e))
  :named FStar.Enumerable_interpretation_Tm_arrow_603c8963987c930c87b384b9f0cbf68e))
(declare-fun Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea))
  :named refinement_kinding_Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Enumerable.fst(65,2-68,3)
      (implies
       ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,2-68,3)
       (forall ((@x7 Term))
        (! (implies
          (HasType @x7 (FStar.Fin.fin (FStar.Enumerable.cardinal @u2 @x3 @x4)))
          ;; def=FStar.Enumerable.fst(65,45-65,64); use=FStar.Enumerable.fst(65,2-68,3)
          (not
           ;; def=FStar.Enumerable.fst(65,45-65,64); use=FStar.Enumerable.fst(65,2-68,3)
           (= (FStar.Seq.Base.index @u2 @x3 @x5 @x7) @x6)))
         :qid refinement_interpretation_Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea.1))
       ;; def=FStar.Enumerable.fst(65,70-65,75); use=FStar.Enumerable.fst(65,2-68,3)
       false)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea))
  :named refinement_interpretation_Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea))
; haseq for Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Enumerable.fst(65,2-68,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea))
  :named haseqTm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea))




(declare-fun Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc (Universe Term Term Term Term) Term)
; typing_Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(65,70-65,75); use=FStar.Enumerable.fst(65,70-65,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc))
  :named typing_Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc))
; interpretation_Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(65,70-65,75); use=FStar.Enumerable.fst(65,70-65,75)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (ApplyTT (Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc @u1 @x2 @x3 @x4 @x5) @x0) Prims.l_False)
    :pattern ((ApplyTT (Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc))
  :named interpretation_Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc))

(declare-fun Tm_abs_84d22f55596693f2e55ead67c520daab (Universe Term Term Term Term) Term)
; typing_Tm_abs_84d22f55596693f2e55ead67c520daab
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,12-65,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_84d22f55596693f2e55ead67c520daab @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 @u0 @x1 @x2))
    :pattern ((Tm_abs_84d22f55596693f2e55ead67c520daab @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_84d22f55596693f2e55ead67c520daab))
  :named typing_Tm_abs_84d22f55596693f2e55ead67c520daab))
; interpretation_Tm_abs_84d22f55596693f2e55ead67c520daab
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,12-65,65)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_84d22f55596693f2e55ead67c520daab @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_not (Prims.eq2 @u1 @x2 (FStar.Seq.Base.index @u1 @x2 @x4 @x0) @x5)))
    :pattern ((ApplyTT (Tm_abs_84d22f55596693f2e55ead67c520daab @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_84d22f55596693f2e55ead67c520daab))
  :named interpretation_Tm_abs_84d22f55596693f2e55ead67c520daab))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,12-65,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))
       (Tm_abs_84d22f55596693f2e55ead67c520daab @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Enumerable.fst(65,12-65,65); use=FStar.Enumerable.fst(65,12-65,65)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2)))
        ;; def=FStar.Enumerable.fst(65,45-65,64); use=FStar.Enumerable.fst(65,45-65,64)
        (not
         ;; def=FStar.Enumerable.fst(65,45-65,64); use=FStar.Enumerable.fst(65,45-65,64)
         (= (FStar.Seq.Base.index @u0 @x1 @x3 @x5) @x4)))
       :qid l_quant_interp_014b0adb2ab4dbe07d7e40aae9d6d7df.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.Fin.fin (FStar.Enumerable.cardinal @u0 @x1 @x2))
        (Tm_abs_84d22f55596693f2e55ead67c520daab @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_014b0adb2ab4dbe07d7e40aae9d6d7df))
  :named l_quant_interp_014b0adb2ab4dbe07d7e40aae9d6d7df))


; Encoding query formula : forall (a: Type)
;   (d: FStar.Enumerable.enumerable a)
;   (s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s == FStar.Enumerable.cardinal a})
;   (n: a).
;   (forall (x: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;       (* - Could not prove post-condition *)
;       forall (y: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;         Prims.hasEq (FStar.Fin.fin (FStar.Enumerable.cardinal a)) /\
;         (x <> y ==>
;           (0 <= x /\ x < FStar.Enumerable.cardinal a ==> x >= 0 /\ x < FStar.Seq.Base.length s) /\
;           (forall (any_result: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;               x == any_result ==>
;               (forall (any_result: a).
;                   FStar.Seq.Base.index s x == any_result ==>
;                   0 <= y /\ y < FStar.Enumerable.cardinal a ==>
;                   y >= 0 /\ y < FStar.Seq.Base.length s)))) /\
;   (forall (any_result: (_: FStar.Fin.fin (FStar.Enumerable.cardinal a) -> Prims.GTot Prims.prop)).
;       (fun x ->
;           forall (y: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;             x <> y ==> ~(FStar.Seq.Base.index s x == FStar.Seq.Base.index s y)) ==
;       any_result ==>
;       (forall (any_result: Prims.prop).
;           (forall (x: FStar.Fin.fin (FStar.Enumerable.cardinal a))
;               (y: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;               x <> y ==> ~(FStar.Seq.Base.index s x == FStar.Seq.Base.index s y)) ==
;           any_result ==>
;           (forall (x: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;               (* - Could not prove post-condition *)
;               forall (y: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                 Prims.hasEq (FStar.Fin.fin (FStar.Enumerable.cardinal a)) /\
;                 (x <> y ==>
;                   (0 <= x /\ x < FStar.Enumerable.cardinal a ==>
;                     x >= 0 /\ x < FStar.Seq.Base.length s) /\
;                   (forall (any_result: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                       x == any_result ==>
;                       (forall (any_result: a).
;                           FStar.Seq.Base.index s x == any_result ==>
;                           0 <= y /\ y < FStar.Enumerable.cardinal a ==>
;                           y >= 0 /\ y < FStar.Seq.Base.length s)))) /\
;           (forall (_:
;               Prims.squash (forall (x: FStar.Fin.fin (FStar.Enumerable.cardinal a))
;                     (y: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                     x <> y ==> ~(FStar.Seq.Base.index s x == FStar.Seq.Base.index s y))).
;               (* - Could not prove post-condition *)
;               forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                 (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length s}\n    got type FStar.Fin.fin (cardinal a) *)
;                 0 <= i /\ i < FStar.Enumerable.cardinal a ==> i >= 0 /\ i < FStar.Seq.Base.length s)
;       )) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (x: FStar.Fin.fin (FStar.Enumerable.cardinal a))
;           (y: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;           x <> y ==> ~(FStar.Seq.Base.index s x == FStar.Seq.Base.index s y)) /\
;       (forall (pure_result: Prims.unit).
;           (exists (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)). FStar.Seq.Base.index s i == n) ==>
;           p pure_result) ==>
;       (forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;           (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length s}\n    got type FStar.Fin.fin (cardinal a) *)
;           0 <= i /\ i < FStar.Enumerable.cardinal a ==> i >= 0 /\ i < FStar.Seq.Base.length s) /\
;       (forall (any_result:
;           (_: FStar.Fin.fin (FStar.Enumerable.cardinal a) -> Prims.GTot Prims.prop)).
;           (fun i -> ~(FStar.Seq.Base.index s i == n)) == any_result ==>
;           (forall (any_result: Prims.prop).
;               (forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                   ~(FStar.Seq.Base.index s i == n)) ==
;               any_result ==>
;               (forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                   (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length s}\n    got type FStar.Fin.fin (cardinal a) *)
;                   0 <= i /\ i < FStar.Enumerable.cardinal a ==>
;                   i >= 0 /\ i < FStar.Seq.Base.length s) /\
;               (forall (any_result:
;                   (
;                         _:
;                           Prims.squash (forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                                 ~(FStar.Seq.Base.index s i == n))
;                       -> Prims.prop)).
;                   (fun _ -> Prims.l_False) == any_result ==>
;                   (forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                       (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length s}\n    got type FStar.Fin.fin (cardinal a) *)
;                       0 <= i /\ i < FStar.Enumerable.cardinal a ==>
;                       i >= 0 /\ i < FStar.Seq.Base.length s) /\
;                   (forall (_:
;                       Prims.squash (forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                             ~(FStar.Seq.Base.index s i == n))).
;                       (* - Could not prove post-condition *)
;                       (forall (x:
;                           FStar.Fin.fin (FStar.Seq.Base.length (FStar.Seq.Properties.snoc s n)))
;                           (y: FStar.Fin.fin (FStar.Seq.Base.length (FStar.Seq.Properties.snoc s n)))
;                         .
;                           x <> y ==>
;                           ~(FStar.Seq.Base.index (FStar.Seq.Properties.snoc s n) x ==
;                             FStar.Seq.Base.index (FStar.Seq.Properties.snoc s n) y)) /\
;                       (forall (return_val:
;                           s:
;                           FStar.Seq.Base.seq a
;                             { forall (x: FStar.Fin.fin (FStar.Seq.Base.length s))
;                                 (y: FStar.Fin.fin (FStar.Seq.Base.length s)).
;                                 x <> y ==> ~(FStar.Seq.Base.index s x == FStar.Seq.Base.index s y) })
;                         .
;                           return_val == FStar.Seq.Properties.snoc s n ==>
;                           FStar.Seq.Base.length (FStar.Seq.Properties.snoc s n) >
;                           FStar.Enumerable.cardinal a)) /\
;                   (forall (any_result:
;                       (
;                             _:
;                               Prims.squash (forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                                     ~(FStar.Seq.Base.index s i == n))
;                           -> Prims.squash Prims.l_False))
;                       (any_result:
;                       Prims.squash ((forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                               ~(FStar.Seq.Base.index s i == n)) ==>
;                           Prims.l_False))
;                       (any_result:
;                       Prims.squash ((forall (i: FStar.Fin.fin (FStar.Enumerable.cardinal a)).
;                               ~(FStar.Seq.Base.index s i == n)) ==>
;                           Prims.l_False)).
;                       p any_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let distinct_seq_enumerates_all’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___570))
       (HasType @x1 (FStar.Enumerable.enumerable uu___570 @x0))
       (HasType @x2 (Tm_refine_6f772aa792eaed934de93b91c7eed0b5 uu___570 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Enumerable.fst(65,2-68,3); use=FStar.Enumerable.fst(65,2-68,3)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
          ;; def=FStar.Enumerable.fst(63,19-63,89); use=FStar.Enumerable.fst(65,2-68,3)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(65,2-68,3)
             (and
              ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(63,47-63,48)
              (or
               label_1
               ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(65,2-68,3)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(65,2-68,3)
                (Prims.hasEq U_zero (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))))
              (implies
               ;; def=FStar.Enumerable.fst(63,47-63,53); use=FStar.Enumerable.fst(65,2-68,3)
               (not (= @x4 @x5))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(65,2-68,3)
               (and
                (implies
                 ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Enumerable.fst(65,2-68,3)
                 (and
                  ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(65,2-68,3)
                  (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x4))
                  ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(65,2-68,3)
                  (<
                   (BoxInt_proj_0 @x4)
                   (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1))))
                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                 (and
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(63,70-63,71)
                  (or
                   label_2
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,2-68,3)
                   (>= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(63,70-63,71)
                  (or
                   label_3
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                   (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Seq.Base.length uu___570 @x0 @x2))))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
                    ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Enumerable.fst(65,2-68,3)
                    (= @x4 @x6))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 @x0)
                       ;; def=Prims.fst(160,41-160,42); use=FStar.Enumerable.fst(65,2-68,3)
                       (= (FStar.Seq.Base.index uu___570 @x0 @x2 @x4) @x7)
                       ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(65,2-68,3)
                       (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x5))
                       ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(65,2-68,3)
                       (<
                        (BoxInt_proj_0 @x5)
                        (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1))))
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(63,88-63,89)
                       (or
                        label_4
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,2-68,3)
                        (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(63,88-63,89)
                       (or
                        label_5
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                        (<
                         (BoxInt_proj_0 @x5)
                         (BoxInt_proj_0 (FStar.Seq.Base.length uu___570 @x0 @x2))))))
                     :qid @query.4)))
                  :qid @query.3))))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 uu___570 @x0 @x1))
           ;; def=Prims.fst(264,55-264,56); use=FStar.Enumerable.fst(65,2-68,3)
           (= (Tm_abs_fc846d519807145cf1a67b06a5cb6418 uu___570 @x0 @x1 @x2) @x4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.prop)
              ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Enumerable.fst(65,2-68,3)
              (=
               (Prims.l_Forall
                U_zero
                (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1))
                (Tm_abs_fc846d519807145cf1a67b06a5cb6418 uu___570 @x0 @x1 @x2))
               @x5))
             ;; def=FStar.Enumerable.fst(65,2-68,3); use=FStar.Enumerable.fst(65,2-68,3)
             (and
              ;; def=FStar.Enumerable.fst(64,11-64,61); use=FStar.Enumerable.fst(65,2-68,3)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
                 ;; def=FStar.Enumerable.fst(62,2-62,7); use=FStar.Enumerable.fst(65,2-68,3)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(65,2-68,3)
                    (and
                     ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(62,2-62,7)
                     (or
                      label_6
                      ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(65,2-68,3)
                      (Valid
                       ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(65,2-68,3)
                       (Prims.hasEq
                        U_zero
                        (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))))
                     (implies
                      ;; def=FStar.Enumerable.fst(63,47-63,53); use=FStar.Enumerable.fst(65,2-68,3)
                      (not (= @x6 @x7))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(65,2-68,3)
                      (and
                       (implies
                        ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Enumerable.fst(65,2-68,3)
                        (and
                         ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(65,2-68,3)
                         (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x6))
                         ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(65,2-68,3)
                         (<
                          (BoxInt_proj_0 @x6)
                          (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1))))
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                        (and
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(63,70-63,71)
                         (or
                          label_7
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,2-68,3)
                          (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0))))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(63,70-63,71)
                         (or
                          label_8
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                          (<
                           (BoxInt_proj_0 @x6)
                           (BoxInt_proj_0 (FStar.Seq.Base.length uu___570 @x0 @x2))))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
                           ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Enumerable.fst(65,2-68,3)
                           (= @x6 @x8))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 @x0)
                              ;; def=Prims.fst(160,41-160,42); use=FStar.Enumerable.fst(65,2-68,3)
                              (= (FStar.Seq.Base.index uu___570 @x0 @x2 @x6) @x9)
                              ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(65,2-68,3)
                              (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x7))
                              ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(65,2-68,3)
                              (<
                               (BoxInt_proj_0 @x7)
                               (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1))))
                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                             (and
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(63,88-63,89)
                              (or
                               label_9
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,2-68,3)
                               (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(63,88-63,89)
                              (or
                               label_10
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                               (<
                                (BoxInt_proj_0 @x7)
                                (BoxInt_proj_0 (FStar.Seq.Base.length uu___570 @x0 @x2))))))
                            :qid @query.10)))
                         :qid @query.9))))))
                   :qid @query.8)))
                :qid @query.7))
              ;; def=FStar.Enumerable.fst(65,2-68,3); use=FStar.Enumerable.fst(65,2-68,3)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (Tm_refine_6dd4abcdc0c48153f3d8e968a9a1ce17 uu___570 @x0 @x1 @x2))
                 ;; def=FStar.Enumerable.fst(64,11-64,61); use=FStar.Enumerable.fst(65,2-68,3)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
                     ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(65,2-68,3)
                     (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x7))
                     ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(65,2-68,3)
                     (<
                      (BoxInt_proj_0 @x7)
                      (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1))))
                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                    (and
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(64,55-64,56)
                     (or
                      label_11
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,2-68,3)
                      (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(64,55-64,56)
                     (or
                      label_12
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,2-68,3)
                      (<
                       (BoxInt_proj_0 @x7)
                       (BoxInt_proj_0 (FStar.Seq.Base.length uu___570 @x0 @x2))))))
                   :qid @query.12)))
                :qid @query.11))))
            :qid @query.6)))
         :qid @query.5))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.Enumerable.fst(63,12-63,89); use=FStar.Enumerable.fst(65,2-68,3)
           (forall ((@x5 Term) (@x6 Term))
            (! (implies
              (and
               (HasType @x5 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
               (HasType @x6 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
               ;; def=FStar.Enumerable.fst(63,47-63,53); use=FStar.Enumerable.fst(65,2-68,3)
               (not (= @x5 @x6)))
              ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(65,2-68,3)
              (not
               ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(65,2-68,3)
               (=
                (FStar.Seq.Base.index uu___570 @x0 @x2 @x5)
                (FStar.Seq.Base.index uu___570 @x0 @x2 @x6))))
             :qid @query.14))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(65,2-68,3)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_13 (HasType @x5 Prims.unit))
               ;; def=FStar.Enumerable.fst(64,11-64,61); use=FStar.Enumerable.fst(65,2-68,3)
               (or
                label_14
                ;; def=FStar.Enumerable.fst(64,11-64,61); use=FStar.Enumerable.fst(65,2-68,3)
                (exists ((@x6 Term))
                 (! (and
                   (HasType @x6 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
                   ;; def=FStar.Enumerable.fst(64,43-64,61); use=FStar.Enumerable.fst(65,2-68,3)
                   (= (FStar.Seq.Base.index uu___570 @x0 @x2 @x6) @x3))
                  :qid @query.16))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(65,2-68,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(65,2-68,3)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(65,2-68,3)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(65,2-68,3)
                (ApplyTT @x4 @x5)))
             :qid @query.15)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(65,2-68,3)
          (and
           ;; def=FStar.Enumerable.fst(65,2-68,3); use=FStar.Enumerable.fst(65,2-68,3)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
               ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(65,57-65,58)
               (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x5))
               ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(65,57-65,58)
               (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1))))
              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,57-65,58)
              (and
               ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,57-65,58)
               (or
                label_15
                ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,57-65,58)
                (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,57-65,58)
               (or
                label_16
                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,57-65,58)
                (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___570 @x0 @x2))))))
             :qid @query.17))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_arrow_3fecf73c9a5846529a4710ccaa687c10 uu___570 @x0 @x1))
               ;; def=Prims.fst(264,55-264,56); use=FStar.Enumerable.fst(65,2-68,3)
               (= (Tm_abs_84d22f55596693f2e55ead67c520daab uu___570 @x0 @x1 @x2 @x3) @x5))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.prop)
                  ;; def=FStar.Classical.Sugar.fsti(123,9-123,10); use=FStar.Enumerable.fst(65,2-68,3)
                  (=
                   (Prims.l_Forall
                    U_zero
                    (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1))
                    (Tm_abs_84d22f55596693f2e55ead67c520daab uu___570 @x0 @x1 @x2 @x3))
                   @x6))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(65,2-68,3)
                 (and
                  ;; def=FStar.Enumerable.fst(65,70-65,75); use=FStar.Enumerable.fst(65,70-65,75)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
                      ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(65,70-65,75)
                      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x7))
                      ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(65,70-65,75)
                      (<
                       (BoxInt_proj_0 @x7)
                       (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1))))
                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,70-65,75)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,57-65,58)
                      (or
                       label_17
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,70-65,75)
                       (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,57-65,58)
                      (or
                       label_18
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,70-65,75)
                       (<
                        (BoxInt_proj_0 @x7)
                        (BoxInt_proj_0 (FStar.Seq.Base.length uu___570 @x0 @x2))))))
                    :qid @query.20))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType
                       @x7
                       (Tm_arrow_4f70eae18a7322cf478f38ab5c7b7e60 uu___570 @x0 @x1 @x2 @x3))
                      ;; def=FStar.Classical.Sugar.fsti(124,9-124,10); use=FStar.Enumerable.fst(65,2-68,3)
                      (= (Tm_abs_97aa1e8a1fedde2bb151bf10b4ead6fc uu___570 @x0 @x1 @x2 @x3) @x7))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(65,2-68,3)
                     (and
                      ;; def=FStar.Enumerable.fst(66,11-68,3); use=FStar.Enumerable.fst(66,11-68,3)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 (FStar.Fin.fin (FStar.Enumerable.cardinal uu___570 @x0 @x1)))
                          ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(66,11-68,3)
                          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x8))
                          ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(66,11-68,3)
                          (<
                           (BoxInt_proj_0 @x8)
                           (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1))))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(66,11-68,3)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(65,57-65,58)
                          (or
                           label_19
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(66,11-68,3)
                           (>= (BoxInt_proj_0 @x8) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(65,57-65,58)
                          (or
                           label_20
                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(66,11-68,3)
                           (<
                            (BoxInt_proj_0 @x8)
                            (BoxInt_proj_0 (FStar.Seq.Base.length uu___570 @x0 @x2))))))
                        :qid @query.22))
                      ;; def=FStar.Enumerable.fst(65,2-68,3); use=FStar.Enumerable.fst(65,2-68,3)
                      (forall ((@x8 Term))
                       (! (implies
                         (HasType
                          @x8
                          (Tm_refine_d9ea7cdbc681d9334ee22868f0d422c2 uu___570 @x0 @x1 @x2 @x3))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(66,11-68,3)
                         (and
                          ;; def=FStar.Enumerable.fst(46,18-46,96); use=FStar.Enumerable.fst(67,50-67,64)
                          (forall ((@x9 Term) (@x10 Term))
                           (! (implies
                             (and
                              (HasType
                               @x9
                               (FStar.Fin.fin
                                (FStar.Seq.Base.length
                                 uu___570
                                 @x0
                                 (FStar.Seq.Properties.snoc uu___570 @x0 @x2 @x3))))
                              (HasType
                               @x10
                               (FStar.Fin.fin
                                (FStar.Seq.Base.length
                                 uu___570
                                 @x0
                                 (FStar.Seq.Properties.snoc uu___570 @x0 @x2 @x3))))
                              ;; def=FStar.Enumerable.fst(46,53-46,59); use=FStar.Enumerable.fst(67,50-67,64)
                              (not (= @x9 @x10)))
                             ;; def=FStar.Enumerable.fst(46,64-46,95); use=FStar.Enumerable.fst(67,50-67,64)
                             (or
                              label_21
                              ;; def=FStar.Enumerable.fst(46,64-46,95); use=FStar.Enumerable.fst(67,50-67,64)
                              (not
                               ;; def=FStar.Enumerable.fst(46,64-46,95); use=FStar.Enumerable.fst(67,50-67,64)
                               (=
                                (FStar.Seq.Base.index
                                 uu___570
                                 @x0
                                 (FStar.Seq.Properties.snoc uu___570 @x0 @x2 @x3)
                                 @x9)
                                (FStar.Seq.Base.index
                                 uu___570
                                 @x0
                                 (FStar.Seq.Properties.snoc uu___570 @x0 @x2 @x3)
                                 @x10)))))
                            :qid @query.24))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.Enumerable.fst(66,11-68,3)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 (Tm_refine_366dd5eea59798de0061f36e969bf9e7 uu___570 @x0))
                              ;; def=Prims.fst(322,26-322,41); use=FStar.Enumerable.fst(66,11-68,3)
                              (= @x9 (FStar.Seq.Properties.snoc uu___570 @x0 @x2 @x3)))
                             ;; def=FStar.Enumerable.fst(48,14-48,42); use=FStar.Enumerable.fst(67,4-67,49)
                             (or
                              label_22
                              ;; def=FStar.Enumerable.fst(48,14-48,42); use=FStar.Enumerable.fst(67,4-67,49)
                              (>
                               (BoxInt_proj_0
                                (FStar.Seq.Base.length
                                 uu___570
                                 @x0
                                 (FStar.Seq.Properties.snoc uu___570 @x0 @x2 @x3)))
                               (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___570 @x0 @x1)))))
                            :qid @query.25))))
                        :qid @query.23))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                      (forall ((@x8 Term))
                       (! (implies
                         (HasType
                          @x8
                          (Tm_arrow_603c8963987c930c87b384b9f0cbf68e uu___570 @x0 @x1 @x2 @x3))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                         (forall ((@x9 Term))
                          (! (implies
                            (HasType
                             @x9
                             (Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea uu___570 @x0 @x1 @x2 @x3))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                            (forall ((@x10 Term))
                             (! (implies
                               (HasType
                                @x10
                                (Tm_refine_7f366b8283173e3a4adc5f8eb0c9b2ea uu___570 @x0 @x1 @x2 @x3))
                               ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                               (Valid
                                ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(65,2-68,3)
                                (ApplyTT @x4 @x10)))
                              :qid @query.28)))
                           :qid @query.27)))
                        :qid @query.26))))
                    :qid @query.21))))
                :qid @query.19)))
             :qid @query.18))))
         :qid @query.13))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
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

; QUERY ID: (FStar.Enumerable.distinct_seq_enumerates_all, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Functions.is_surj (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 (Term Universe Universe Term Term) Term)
; Equation for FStar.Functions.is_surj
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(11,4-11,11); use=FStar.Functions.fsti(11,4-11,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4)
     (Prims.l_Forall @u1 @x3 (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x3 @u1 @u0 @x2 @x4)))
    :pattern ((FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))
    :qid defn_equation_FStar.Functions.is_surj))
  :named defn_equation_FStar.Functions.is_surj))
; Equation for FStar.Functions.is_surj
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(11,4-11,11); use=FStar.Functions.fsti(11,4-11,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))
     ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x3)
        ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
        (exists ((@x6 Term))
         (! (and
           (HasType @x6 @x2)
           ;; def=FStar.Functions.fsti(12,30-12,38); use=FStar.Functions.fsti(12,30-12,38)
           (= (ApplyTT @x4 @x6) @x5))
          :qid equation_FStar.Functions.is_surj.2)))
       :qid equation_FStar.Functions.is_surj.1)))
    :pattern ((FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.is_surj))
  :named equation_FStar.Functions.is_surj))
; interpretation_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x1 @u2 @u3 @x4 @x5) @x0)
     (Prims.l_Exists @u3 @x4 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x4 @u3 @u2 @x1 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591))
  :named interpretation_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x1 @u0 @u2 @x3 @x4)))
     ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x1)
        ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
        (exists ((@x6 Term))
         (! (and
           (HasType @x6 @x3)
           ;; def=FStar.Functions.fsti(12,30-12,38); use=FStar.Functions.fsti(12,30-12,38)
           (= (ApplyTT @x4 @x6) @x5))
          :qid l_quant_interp_665d8c7b6ac39d7a71f1771338a9dc97.2)))
       :qid l_quant_interp_665d8c7b6ac39d7a71f1771338a9dc97.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x1 @u0 @u2 @x3 @x4))))
    :qid l_quant_interp_665d8c7b6ac39d7a71f1771338a9dc97))
  :named l_quant_interp_665d8c7b6ac39d7a71f1771338a9dc97))
; free var typing
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(11,4-11,11); use=FStar.Functions.fsti(11,4-11,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.is_surj))
  :named typing_FStar.Functions.is_surj))
; typing_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,2-12,38); use=FStar.Functions.fsti(12,2-12,38)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591))
  :named typing_Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591))
(push) ;; push{1
; universe local constant
(declare-fun uu___166 () Universe)
; universe local constant
(declare-fun uu___167 () Universe)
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



; _: fin any_result -> Prims.GTot prop
(declare-fun Tm_arrow_a983944420b2a24dd71bacfad2c2855f (Term) Term)
; kinding_Tm_arrow_a983944420b2a24dd71bacfad2c2855f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,26-77,31); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a983944420b2a24dd71bacfad2c2855f))
  :named kinding_Tm_arrow_a983944420b2a24dd71bacfad2c2855f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,26-77,31); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x2)))
    :qid FStar.Enumerable_pre_typing_Tm_arrow_a983944420b2a24dd71bacfad2c2855f))
  :named FStar.Enumerable_pre_typing_Tm_arrow_a983944420b2a24dd71bacfad2c2855f))
; interpretation_Tm_arrow_a983944420b2a24dd71bacfad2c2855f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,26-77,31); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x1))
     (and
      ;; def=FStar.Enumerable.fst(77,26-77,31); use=FStar.Enumerable.fst(75,3-81,5)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (FStar.Fin.fin @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Enumerable_interpretation_Tm_arrow_a983944420b2a24dd71bacfad2c2855f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x1)))
    :qid FStar.Enumerable_interpretation_Tm_arrow_a983944420b2a24dd71bacfad2c2855f))
  :named FStar.Enumerable_interpretation_Tm_arrow_a983944420b2a24dd71bacfad2c2855f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_e3f8eb1fb61ab723fb7da9772460f6f8))
  :named @kick_partial_app_e3f8eb1fb61ab723fb7da9772460f6f8))

(declare-fun Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(78,30-78,56); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9))
  :named refinement_kinding_Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(78,30-78,56); use=FStar.Enumerable.fst(75,3-81,5)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Enumerable.fst(78,30-78,56); use=FStar.Enumerable.fst(75,3-81,5)
      (exists ((@x8 Term))
       (! (and
         (HasType @x8 @x4)
         ;; def=FStar.Enumerable.fst(78,44-78,56); use=FStar.Enumerable.fst(75,3-81,5)
         (=
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u3) @x4) @x5)
            @x6)
           @x8)
          @x7))
        :qid refinement_interpretation_Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9))
  :named refinement_interpretation_Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9))
; haseq for Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(78,30-78,56); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_87cf9407a145e2fa1bc4d3e259ea88c9))
  :named haseqTm_refine_87cf9407a145e2fa1bc4d3e259ea88c9))
; x: b -> squash (exists (x: a). inj.f x == x)
(declare-fun Tm_arrow_c60dc9051c9abc83f47c8c8241448b86 (Term Universe Universe Term Term) Term)
; kinding_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(71,5-71,6); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_c60dc9051c9abc83f47c8c8241448b86 @x0 @u1 @u2 @x3 @x4) (Tm_type @u2))
    :pattern
     ((HasType (Tm_arrow_c60dc9051c9abc83f47c8c8241448b86 @x0 @u1 @u2 @x3 @x4) (Tm_type @u2)))
    :qid kinding_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86))
  :named kinding_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(71,5-71,6); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c60dc9051c9abc83f47c8c8241448b86 @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c60dc9051c9abc83f47c8c8241448b86 @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Enumerable_pre_typing_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86))
  :named FStar.Enumerable_pre_typing_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86))
; interpretation_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(71,5-71,6); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c60dc9051c9abc83f47c8c8241448b86 @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Enumerable.fst(71,5-71,6); use=FStar.Enumerable.fst(75,3-81,5)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_87cf9407a145e2fa1bc4d3e259ea88c9 @u2 @u3 @x4 @x1 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Enumerable_interpretation_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c60dc9051c9abc83f47c8c8241448b86 @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Enumerable_interpretation_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86))
  :named FStar.Enumerable_interpretation_Tm_arrow_c60dc9051c9abc83f47c8c8241448b86))

(declare-fun Tm_refine_7aaa215987ff4582cd4ec012afab09e9 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7aaa215987ff4582cd4ec012afab09e9 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7aaa215987ff4582cd4ec012afab09e9 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7aaa215987ff4582cd4ec012afab09e9))
  :named refinement_kinding_Tm_refine_7aaa215987ff4582cd4ec012afab09e9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7aaa215987ff4582cd4ec012afab09e9 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Enumerable.fst(75,3-81,5)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=FStar.Enumerable.fst(78,30-78,56); use=FStar.Enumerable.fst(75,3-81,5)
         (exists ((@x8 Term))
          (! (and
            (HasType @x8 @x5)
            ;; def=FStar.Enumerable.fst(78,44-78,56); use=FStar.Enumerable.fst(75,3-81,5)
            (=
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u3 @u2) @x5) @x4)
               @x6)
              @x8)
             @x7))
           :qid refinement_interpretation_Tm_refine_7aaa215987ff4582cd4ec012afab09e9.2)))
        :qid refinement_interpretation_Tm_refine_7aaa215987ff4582cd4ec012afab09e9.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7aaa215987ff4582cd4ec012afab09e9 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7aaa215987ff4582cd4ec012afab09e9))
  :named refinement_interpretation_Tm_refine_7aaa215987ff4582cd4ec012afab09e9))
; haseq for Tm_refine_7aaa215987ff4582cd4ec012afab09e9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Enumerable.fst(75,3-81,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7aaa215987ff4582cd4ec012afab09e9 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7aaa215987ff4582cd4ec012afab09e9 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7aaa215987ff4582cd4ec012afab09e9))
  :named haseqTm_refine_7aaa215987ff4582cd4ec012afab09e9))



(declare-fun Tm_abs_43ca5338eb0a22149dc63ef748e91666 (Term Term Universe Term Term) Term)
; typing_Tm_abs_43ca5338eb0a22149dc63ef748e91666
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,19-77,78); use=FStar.Enumerable.fst(77,19-77,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_43ca5338eb0a22149dc63ef748e91666 @x0 @x1 @u2 @x3 @x4)
     (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x0))
    :pattern ((Tm_abs_43ca5338eb0a22149dc63ef748e91666 @x0 @x1 @u2 @x3 @x4))
    :qid typing_Tm_abs_43ca5338eb0a22149dc63ef748e91666))
  :named typing_Tm_abs_43ca5338eb0a22149dc63ef748e91666))
; interpretation_Tm_abs_43ca5338eb0a22149dc63ef748e91666
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,19-77,78); use=FStar.Enumerable.fst(77,19-77,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_43ca5338eb0a22149dc63ef748e91666 @x1 @x2 @u3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_disEquality (FStar.Fin.fin @x1) @x2 @x0))
      (Prims.l_not
       (Prims.eq2
        @u3
        @x4
        (FStar.Seq.Base.index @u3 @x4 @x5 @x2)
        (FStar.Seq.Base.index @u3 @x4 @x5 @x0)))))
    :pattern ((ApplyTT (Tm_abs_43ca5338eb0a22149dc63ef748e91666 @x1 @x2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_43ca5338eb0a22149dc63ef748e91666))
  :named interpretation_Tm_abs_43ca5338eb0a22149dc63ef748e91666))

(declare-fun Tm_abs_d52149e412895c88f85ccb7631021d78 (Term Universe Term Term) Term)
; typing_Tm_abs_d52149e412895c88f85ccb7631021d78
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,19-77,78); use=FStar.Enumerable.fst(77,19-77,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d52149e412895c88f85ccb7631021d78 @x0 @u1 @x2 @x3)
     (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x0))
    :pattern ((Tm_abs_d52149e412895c88f85ccb7631021d78 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d52149e412895c88f85ccb7631021d78))
  :named typing_Tm_abs_d52149e412895c88f85ccb7631021d78))
; interpretation_Tm_abs_d52149e412895c88f85ccb7631021d78
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,19-77,78); use=FStar.Enumerable.fst(77,19-77,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d52149e412895c88f85ccb7631021d78 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.Fin.fin @x1)
      (Tm_abs_43ca5338eb0a22149dc63ef748e91666 @x1 @x0 @u2 @x3 @x4)))
    :pattern ((ApplyTT (Tm_abs_d52149e412895c88f85ccb7631021d78 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d52149e412895c88f85ccb7631021d78))
  :named interpretation_Tm_abs_d52149e412895c88f85ccb7631021d78))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,11-77,79); use=FStar.Enumerable.fst(77,11-77,79)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.Fin.fin @x0)
       (Tm_abs_d52149e412895c88f85ccb7631021d78 @x0 @u1 @x2 @x3)))
     ;; def=FStar.Enumerable.fst(77,11-77,79); use=FStar.Enumerable.fst(77,11-77,79)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x4 (FStar.Fin.fin @x0))
         (HasType @x5 (FStar.Fin.fin @x0))
         ;; def=FStar.Enumerable.fst(77,34-77,40); use=FStar.Enumerable.fst(77,34-77,40)
         (not (= @x4 @x5)))
        ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,45-77,78)
        (not
         ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,45-77,78)
         (= (FStar.Seq.Base.index @u1 @x2 @x3 @x4) (FStar.Seq.Base.index @u1 @x2 @x3 @x5))))
       :qid l_quant_interp_951ae53935e7f7b8b4d2d23aaf78c8b0.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.Fin.fin @x0)
        (Tm_abs_d52149e412895c88f85ccb7631021d78 @x0 @u1 @x2 @x3))))
    :qid l_quant_interp_951ae53935e7f7b8b4d2d23aaf78c8b0))
  :named l_quant_interp_951ae53935e7f7b8b4d2d23aaf78c8b0))


; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(77,19-77,78); use=FStar.Enumerable.fst(77,19-77,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.Fin.fin @x0)
       (Tm_abs_43ca5338eb0a22149dc63ef748e91666 @x0 @x1 @u2 @x3 @x4)))
     ;; def=FStar.Enumerable.fst(77,19-77,78); use=FStar.Enumerable.fst(77,19-77,78)
     (forall ((@x5 Term))
      (! (implies
        (and
         (HasType @x5 (FStar.Fin.fin @x0))
         ;; def=FStar.Enumerable.fst(77,34-77,40); use=FStar.Enumerable.fst(77,34-77,40)
         (not (= @x1 @x5)))
        ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,45-77,78)
        (not
         ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,45-77,78)
         (= (FStar.Seq.Base.index @u2 @x3 @x4 @x1) (FStar.Seq.Base.index @u2 @x3 @x4 @x5))))
       :qid l_quant_interp_336ffd620ff35ca1d1454e2f2e8644ac.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.Fin.fin @x0)
        (Tm_abs_43ca5338eb0a22149dc63ef748e91666 @x0 @x1 @u2 @x3 @x4))))
    :qid l_quant_interp_336ffd620ff35ca1d1454e2f2e8644ac))
  :named l_quant_interp_336ffd620ff35ca1d1454e2f2e8644ac))






(declare-fun
 Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb
 (Term Term Universe Universe Term Term Term)
 Term)
; typing_Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(76,52-76,68); use=FStar.Enumerable.fst(76,52-76,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb @x0 @x1 @u2 @u3 @x4 @x5 @x6)
     (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x0 @x1 @u2))
    :pattern ((Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb @x0 @x1 @u2 @u3 @x4 @x5 @x6))
    :qid typing_Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb))
  :named typing_Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb))
; interpretation_Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Enumerable.fst(76,52-76,68); use=FStar.Enumerable.fst(76,52-76,68)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb @x1 @x2 @u3 @u4 @x5 @x6 @x7) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u4 @u3) @x5) @x2)
       @x6)
      (FStar.Enumerable.of_nat @u4 @x5 @x7 @x0)))
    :pattern ((ApplyTT (Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb @x1 @x2 @u3 @u4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb))
  :named interpretation_Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb))





; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (_: FStar.Enumerable.enumerable a)
;   (_: FStar.Enumerable.enumerable b)
;   (inj: FStar.Injection.injection a b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Enumerable.cardinal a == FStar.Enumerable.cardinal b /\
;     (forall (pure_result: Prims.unit). FStar.Functions.is_surj inj.f ==> p pure_result) ==>
;     (forall (any_result: Prims.nat).
;         FStar.Enumerable.cardinal a == any_result ==>
;         (forall (i: Prims.nat{i < any_result}).
;             (* - Could not prove post-condition *)
;             i >= 0 /\ i < any_result ==> 0 <= i /\ i < FStar.Enumerable.cardinal a) /\
;         (forall (any_result: (i: Prims.nat{i < any_result} -> Prims.GTot b)).
;             (fun i -> inj.f (FStar.Enumerable.of_nat i)) == any_result ==>
;             (forall (any_result: FStar.Seq.Base.seq b).
;                 FStar.Seq.Base.init_ghost any_result (fun i -> inj.f (FStar.Enumerable.of_nat i)) ==
;                 any_result ==>
;                 (forall (x: FStar.Fin.fin any_result).
;                     (* - Could not prove post-condition *)
;                     forall (y: FStar.Fin.fin any_result).
;                       Prims.hasEq (FStar.Fin.fin any_result) /\
;                       (x <> y ==>
;                         (0 <= x /\ x < any_result ==> x >= 0 /\ x < FStar.Seq.Base.length any_result
;                         ) /\
;                         (forall (any_result: FStar.Fin.fin any_result).
;                             x == any_result ==>
;                             (forall (any_result: b).
;                                 FStar.Seq.Base.index any_result x == any_result ==>
;                                 0 <= y /\ y < any_result ==>
;                                 y >= 0 /\ y < FStar.Seq.Base.length any_result)))) /\
;                 (forall (any_result: (_: FStar.Fin.fin any_result -> Prims.GTot Prims.prop)).
;                     (fun x ->
;                         forall (y: FStar.Fin.fin any_result).
;                           x <> y ==>
;                           ~(FStar.Seq.Base.index any_result x == FStar.Seq.Base.index any_result y)) ==
;                     any_result ==>
;                     (forall (any_result: Prims.prop).
;                         (forall (x: FStar.Fin.fin any_result) (y: FStar.Fin.fin any_result).
;                             x <> y ==>
;                             ~(FStar.Seq.Base.index any_result x == FStar.Seq.Base.index any_result y
;                             )) ==
;                         any_result ==>
;                         (forall (x: FStar.Fin.fin any_result) (y: FStar.Fin.fin any_result).
;                             x <> y ==>
;                             ~(FStar.Seq.Base.index any_result x == FStar.Seq.Base.index any_result y
;                             )) /\
;                         (forall (pure_result: Prims.unit).
;                             (forall (x: FStar.Fin.fin any_result) (y: FStar.Fin.fin any_result).
;                                 x <> y ==>
;                                 ~(FStar.Seq.Base.index any_result x ==
;                                   FStar.Seq.Base.index any_result y)) ==>
;                             (forall (y: b).
;                                 (* - Could not prove post-condition *)
;                                 FStar.Seq.Base.length any_result == FStar.Enumerable.cardinal b /\
;                                 (forall (any_result: FStar.Seq.Base.seq b).
;                                     any_result == any_result ==>
;                                     (forall (x: FStar.Fin.fin (FStar.Enumerable.cardinal b))
;                                         (y: FStar.Fin.fin (FStar.Enumerable.cardinal b)).
;                                         x <> y ==>
;                                         ~(FStar.Seq.Base.index any_result x ==
;                                           FStar.Seq.Base.index any_result y)) /\
;                                     (forall (pure_result: Prims.unit).
;                                         (exists (i: FStar.Fin.fin (FStar.Enumerable.cardinal b)).
;                                             FStar.Seq.Base.index any_result i == y) ==>
;                                         (exists (x: a). inj.f x == y)))) /\
;                             (forall (any_result:
;                                 (x: b -> Prims.squash (exists (x: a). inj.f x == x)))
;                                 (any_result:
;                                 Prims.squash (forall (x: b). exists (x: a). inj.f x == x))
;                                 (any_result:
;                                 Prims.squash (forall (x: b). exists (x: a). inj.f x == x)).
;                                 p any_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let injection_equal_cardinal_implies_bijection’
(push) ;; push{0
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
       (HasType @x0 (Tm_type uu___166))
       (HasType @x1 (Tm_type uu___167))
       (HasType @x2 (FStar.Enumerable.enumerable uu___166 @x0))
       (HasType @x3 (FStar.Enumerable.enumerable uu___167 @x1))
       (HasType @x4 (FStar.Injection.injection uu___166 uu___167 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Enumerable.fst(73,20-73,50); use=FStar.Enumerable.fst(75,3-81,5)
          (=
           (FStar.Enumerable.cardinal uu___166 @x0 @x2)
           (FStar.Enumerable.cardinal uu___167 @x1 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(75,3-81,5)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Enumerable.fst(74,20-74,49); use=FStar.Enumerable.fst(75,3-81,5)
              (or
               label_2
               ;; def=FStar.Enumerable.fst(74,20-74,49); use=FStar.Enumerable.fst(75,3-81,5)
               (Valid
                ;; def=FStar.Enumerable.fst(74,20-74,49); use=FStar.Enumerable.fst(75,3-81,5)
                (FStar.Functions.is_surj
                 uu___166
                 uu___167
                 @x0
                 @x1
                 (FStar.Injection.__proj__Mkinjection__item__f uu___166 uu___167 @x0 @x1 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(75,3-81,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(75,3-81,5)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(75,3-81,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Enumerable.fst(75,3-81,5)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(75,3-81,5)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.nat)
             ;; def=FStar.Enumerable.fst(75,8-75,25); use=FStar.Enumerable.fst(75,8-75,25)
             (= (FStar.Enumerable.cardinal uu___166 @x0 @x2) @x6))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(75,3-81,5)
            (and
             ;; def=FStar.Enumerable.fst(75,3-81,5); use=FStar.Enumerable.fst(75,3-81,5)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x6))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(76,66-76,67)
                 (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=FStar.Seq.Base.fsti(44,79-44,86); use=FStar.Enumerable.fst(76,66-76,67)
                 (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 @x6)))
                ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Enumerable.fst(76,66-76,67)
                (and
                 ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(76,66-76,67)
                 (or
                  label_3
                  ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(76,66-76,67)
                  (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x7)))
                 ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(76,66-76,67)
                 (or
                  label_4
                  ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(76,66-76,67)
                  (<
                   (BoxInt_proj_0 @x7)
                   (BoxInt_proj_0 (FStar.Enumerable.cardinal uu___166 @x0 @x2))))))
               :qid @query.4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(75,3-81,5)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_ghost_arrow_a8a90524fb0e7c16cdc0d2ee5c9c8102 @x6 @x1 uu___167))
                 ;; def=FStar.Seq.Base.fsti(44,60-44,68); use=FStar.Enumerable.fst(75,3-81,5)
                 (=
                  (Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb @x6 @x1 uu___167 uu___166 @x0 @x4 @x2)
                  @x7))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(75,3-81,5)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (FStar.Seq.Base.seq uu___167 @x1))
                    ;; def=FStar.Enumerable.fst(76,8-76,69); use=FStar.Enumerable.fst(76,8-76,69)
                    (=
                     (FStar.Seq.Base.init_ghost
                      uu___167
                      @x1
                      @x6
                      (Tm_abs_ba1c7ed638338a0c05e7fc8156efa3bb @x6 @x1 uu___167 uu___166 @x0 @x4 @x2))
                     @x8))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(75,3-81,5)
                   (and
                    ;; def=FStar.Enumerable.fst(75,3-81,5); use=FStar.Enumerable.fst(75,3-81,5)
                    (forall ((@x9 Term))
                     (! (implies
                       (HasType @x9 (FStar.Fin.fin @x6))
                       ;; def=FStar.Enumerable.fst(77,19-77,78); use=FStar.Enumerable.fst(77,19-77,78)
                       (forall ((@x10 Term))
                        (! (implies
                          (HasType @x10 (FStar.Fin.fin @x6))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(77,34-77,78)
                          (and
                           ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(77,34-77,35)
                           (or
                            label_5
                            ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(77,34-77,35)
                            (Valid
                             ;; def=Prims.fst(90,23-90,30); use=FStar.Enumerable.fst(77,34-77,35)
                             (Prims.hasEq U_zero (FStar.Fin.fin @x6))))
                           (implies
                            ;; def=FStar.Enumerable.fst(77,34-77,40); use=FStar.Enumerable.fst(77,34-77,40)
                            (not (= @x9 @x10))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(77,34-77,78)
                            (and
                             (implies
                              ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Enumerable.fst(77,58-77,59)
                              (and
                               ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(77,58-77,59)
                               (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x9))
                               ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(77,58-77,59)
                               (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 @x6)))
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(77,58-77,59)
                              (and
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(77,58-77,59)
                               (or
                                label_6
                                ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(77,58-77,59)
                                (>= (BoxInt_proj_0 @x9) (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(77,58-77,59)
                               (or
                                label_7
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(77,58-77,59)
                                (<
                                 (BoxInt_proj_0 @x9)
                                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___167 @x1 @x8))))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(77,34-77,78)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 (FStar.Fin.fin @x6))
                                 ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Enumerable.fst(77,34-77,78)
                                 (= @x9 @x11))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(77,34-77,78)
                                (forall ((@x12 Term))
                                 (! (implies
                                   (and
                                    (HasType @x12 @x1)
                                    ;; def=Prims.fst(160,41-160,42); use=FStar.Enumerable.fst(77,34-77,78)
                                    (= (FStar.Seq.Base.index uu___167 @x1 @x8 @x9) @x12)
                                    ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Enumerable.fst(77,77-77,78)
                                    (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x10))
                                    ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Enumerable.fst(77,77-77,78)
                                    (< (BoxInt_proj_0 @x10) (BoxInt_proj_0 @x6)))
                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(77,77-77,78)
                                   (and
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(77,77-77,78)
                                    (or
                                     label_8
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Enumerable.fst(77,77-77,78)
                                     (>= (BoxInt_proj_0 @x10) (BoxInt_proj_0 (BoxInt 0))))
                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(77,77-77,78)
                                    (or
                                     label_9
                                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Enumerable.fst(77,77-77,78)
                                     (<
                                      (BoxInt_proj_0 @x10)
                                      (BoxInt_proj_0 (FStar.Seq.Base.length uu___167 @x1 @x8))))))
                                  :qid @query.10)))
                               :qid @query.9))))))
                         :qid @query.8)))
                      :qid @query.7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(75,3-81,5)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 (Tm_arrow_a983944420b2a24dd71bacfad2c2855f @x6))
                        ;; def=Prims.fst(264,55-264,56); use=FStar.Enumerable.fst(75,3-81,5)
                        (= (Tm_abs_d52149e412895c88f85ccb7631021d78 @x6 uu___167 @x1 @x8) @x9))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(75,3-81,5)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType @x10 Prims.prop)
                           ;; def=Prims.fst(620,13-620,14); use=FStar.Enumerable.fst(75,3-81,5)
                           (=
                            (Prims.l_Forall
                             U_zero
                             (FStar.Fin.fin @x6)
                             (Tm_abs_d52149e412895c88f85ccb7631021d78 @x6 uu___167 @x1 @x8))
                            @x10))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.Enumerable.fst(77,4-77,10)
                          (and
                           ;; def=FStar.Enumerable.fst(77,11-77,79); use=FStar.Enumerable.fst(77,4-77,10)
                           (forall ((@x11 Term) (@x12 Term))
                            (! (implies
                              (and
                               (HasType @x11 (FStar.Fin.fin @x6))
                               (HasType @x12 (FStar.Fin.fin @x6))
                               ;; def=FStar.Enumerable.fst(77,34-77,40); use=FStar.Enumerable.fst(77,4-77,10)
                               (not (= @x11 @x12)))
                              ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,4-77,10)
                              (or
                               label_10
                               ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,4-77,10)
                               (not
                                ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,4-77,10)
                                (=
                                 (FStar.Seq.Base.index uu___167 @x1 @x8 @x11)
                                 (FStar.Seq.Base.index uu___167 @x1 @x8 @x12)))))
                             :qid @query.13))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(77,4-77,10)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 Prims.unit)
                               ;; def=FStar.Enumerable.fst(77,11-77,79); use=FStar.Enumerable.fst(77,4-77,10)
                               (forall ((@x12 Term) (@x13 Term))
                                (! (implies
                                  (and
                                   (HasType @x12 (FStar.Fin.fin @x6))
                                   (HasType @x13 (FStar.Fin.fin @x6))
                                   ;; def=FStar.Enumerable.fst(77,34-77,40); use=FStar.Enumerable.fst(77,4-77,10)
                                   (not (= @x12 @x13)))
                                  ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,4-77,10)
                                  (not
                                   ;; def=FStar.Enumerable.fst(77,45-77,78); use=FStar.Enumerable.fst(77,4-77,10)
                                   (=
                                    (FStar.Seq.Base.index uu___167 @x1 @x8 @x12)
                                    (FStar.Seq.Base.index uu___167 @x1 @x8 @x13))))
                                 :qid @query.15)))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(75,3-81,5)
                              (and
                               ;; def=FStar.Enumerable.fst(75,3-81,5); use=FStar.Enumerable.fst(75,3-81,5)
                               (forall ((@x12 Term))
                                (! (implies
                                  (HasType @x12 @x1)
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Enumerable.fst(79,9-81,5)
                                  (and
                                   ;; def=FStar.Enumerable.fst(61,79-61,108); use=FStar.Enumerable.fst(80,34-80,36)
                                   (or
                                    label_11
                                    ;; def=FStar.Enumerable.fst(61,79-61,108); use=FStar.Enumerable.fst(80,34-80,36)
                                    (=
                                     (FStar.Seq.Base.length uu___167 @x1 @x8)
                                     (FStar.Enumerable.cardinal uu___167 @x1 @x3)))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(79,9-81,5)
                                   (forall ((@x13 Term))
                                    (! (implies
                                      (and
                                       (HasType @x13 (FStar.Seq.Base.seq uu___167 @x1))
                                       ;; def=FStar.Enumerable.fst(61,66-76,10); use=FStar.Enumerable.fst(79,9-81,5)
                                       (= @x8 @x13))
                                      ;; def=Prims.fst(409,29-409,97); use=FStar.Enumerable.fst(80,6-80,33)
                                      (and
                                       ;; def=FStar.Enumerable.fst(63,12-63,89); use=FStar.Enumerable.fst(80,6-80,33)
                                       (forall ((@x14 Term) (@x15 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x14
                                            (FStar.Fin.fin
                                             (FStar.Enumerable.cardinal uu___167 @x1 @x3)))
                                           (HasType
                                            @x15
                                            (FStar.Fin.fin
                                             (FStar.Enumerable.cardinal uu___167 @x1 @x3)))
                                           ;; def=FStar.Enumerable.fst(63,47-63,53); use=FStar.Enumerable.fst(80,6-80,33)
                                           (not (= @x14 @x15)))
                                          ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(80,6-80,33)
                                          (or
                                           label_12
                                           ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(80,6-80,33)
                                           (not
                                            ;; def=FStar.Enumerable.fst(63,58-63,89); use=FStar.Enumerable.fst(80,6-80,33)
                                            (=
                                             (FStar.Seq.Base.index uu___167 @x1 @x8 @x14)
                                             (FStar.Seq.Base.index uu___167 @x1 @x8 @x15)))))
                                         :qid @query.18))
                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Enumerable.fst(80,6-80,33)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (and
                                           (HasType @x14 Prims.unit)
                                           ;; def=FStar.Enumerable.fst(64,11-64,61); use=FStar.Enumerable.fst(80,6-80,33)
                                           (exists ((@x15 Term))
                                            (! (and
                                              (HasType
                                               @x15
                                               (FStar.Fin.fin
                                                (FStar.Enumerable.cardinal uu___167 @x1 @x3)))
                                              ;; def=FStar.Enumerable.fst(64,43-64,61); use=FStar.Enumerable.fst(80,6-80,33)
                                              (= (FStar.Seq.Base.index uu___167 @x1 @x8 @x15) @x12))
                                             :qid @query.20)))
                                          ;; def=FStar.Enumerable.fst(78,30-78,56); use=FStar.Enumerable.fst(79,9-81,5)
                                          (or
                                           label_13
                                           ;; def=FStar.Enumerable.fst(78,30-78,56); use=FStar.Enumerable.fst(79,9-81,5)
                                           (exists ((@x15 Term))
                                            (! (and
                                              (HasType @x15 @x0)
                                              ;; def=FStar.Enumerable.fst(78,44-78,56); use=FStar.Enumerable.fst(79,9-81,5)
                                              (=
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (FStar.Injection.__proj__Mkinjection__item__f@tok
                                                    uu___166
                                                    uu___167)
                                                   @x0)
                                                  @x1)
                                                 @x4)
                                                @x15)
                                               @x12))
                                             :qid @query.21))))
                                         :qid @query.19))))
                                     :qid @query.17))))
                                 :qid @query.16))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(75,3-81,5)
                               (forall ((@x12 Term))
                                (! (implies
                                  (HasType
                                   @x12
                                   (Tm_arrow_c60dc9051c9abc83f47c8c8241448b86
                                    @x1
                                    uu___166
                                    uu___167
                                    @x0
                                    @x4))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(75,3-81,5)
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (HasType
                                      @x13
                                      (Tm_refine_7aaa215987ff4582cd4ec012afab09e9
                                       uu___167
                                       uu___166
                                       @x1
                                       @x0
                                       @x4))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Enumerable.fst(75,3-81,5)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (HasType
                                         @x14
                                         (Tm_refine_7aaa215987ff4582cd4ec012afab09e9
                                          uu___167
                                          uu___166
                                          @x1
                                          @x0
                                          @x4))
                                        ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(75,3-81,5)
                                        (Valid
                                         ;; def=Prims.fst(419,90-419,102); use=FStar.Enumerable.fst(75,3-81,5)
                                         (ApplyTT @x5 @x14)))
                                       :qid @query.24)))
                                    :qid @query.23)))
                                 :qid @query.22))))
                             :qid @query.14))))
                         :qid @query.12)))
                      :qid @query.11))))
                  :qid @query.6)))
               :qid @query.5))))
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

; QUERY ID: (FStar.Enumerable.injection_equal_cardinal_implies_bijection, 1)
; STATUS: unsat
