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
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
; projectee: bijection a b -> Prims.GTot (_: a -> Prims.GTot b)
(declare-fun Tm_arrow_060ca3b8637c2d96c521210b38e0612a (Universe Universe) Term)
; projectee: bijection a b -> Prims.GTot (_: b -> Prims.GTot a)
(declare-fun Tm_arrow_1be4c7045871ee049c09a677875e1d62 (Universe Universe) Term)
; x: a -> squash (left (right x) == x)
(declare-fun Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 (Term Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
(declare-fun Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_eaaf716b226d372cea862801f854423f (Universe Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Bijection.Mkbijection ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 161)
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
;;; Fact-ids: Name FStar.Ghost.elift1; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4))
     ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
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
   (! (= 161 (Term_constr_id (FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.Bijection.Mkbijection @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.Bijection.Mkbijection))
  :named constructor_distinct_FStar.Bijection.Mkbijection))
; Constructor distinct
;;; Fact-ids: Name FStar.Bijection.bijection; Namespace FStar.Bijection; Name FStar.Bijection.Mkbijection; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(16,5-16,14); use=FStar.Bijection.fsti(16,5-16,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 144 (Term_constr_id (FStar.Bijection.bijection @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Bijection.bijection @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Bijection.bijection))
  :named constructor_distinct_FStar.Bijection.bijection))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
   (! (= 145 (Term_constr_id (FStar.Bijection.bijection@tok @u0 @u1)))
    :pattern ((FStar.Bijection.bijection@tok @u0 @u1))
    :qid fresh_token_FStar.Bijection.bijection@tok))
  :named fresh_token_FStar.Bijection.bijection@tok))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
;;; Fact-ids: Name FStar.Ghost.elift1; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___239 () Universe)
; universe local constant
(declare-fun uu___240 () Universe)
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
    :qid @kick_partial_app_6776fd5cd119a60943e6da10a1dcdc87))
  :named @kick_partial_app_6776fd5cd119a60943e6da10a1dcdc87))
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
    :qid @kick_partial_app_3791cf69c90bca6d60afa333214660c7))
  :named @kick_partial_app_3791cf69c90bca6d60afa333214660c7))












; Encoding query formula : forall (a: Type) (b: Type) (d: a =~ b) (x: a) (y: b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (d.right x == y <==> x == d.left y) ==> p pure_result) ==>
;     (forall (b: Prims.squash (d.right (d.left y) == y))
;         (any_result: Prims.squash (d.right (d.left y) == y))
;         (b: Prims.squash (d.left (d.right x) == x))
;         (any_result: Prims.squash (d.left (d.right x) == x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_inv_nopat’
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
       (HasType @x0 (Tm_type uu___239))
       (HasType @x1 (Tm_type uu___240))
       (HasType @x2 (FStar.Bijection.op_Equals_Tilde uu___239 uu___240 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(7,4-8,18)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Bijection.fst(6,10-6,45); use=FStar.Bijection.fst(7,4-8,18)
              (or
               label_2
               ;; def=FStar.Bijection.fst(6,10-6,45); use=FStar.Bijection.fst(7,4-8,18)
               (iff
                ;; def=FStar.Bijection.fst(6,11-6,25); use=FStar.Bijection.fst(7,4-8,18)
                (=
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___239 uu___240)
                     @x0)
                    @x1)
                   @x2)
                  @x3)
                 @x4)
                ;; def=FStar.Bijection.fst(6,31-6,44); use=FStar.Bijection.fst(7,4-8,18)
                (=
                 @x3
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___239 uu___240)
                     @x0)
                    @x1)
                   @x2)
                  @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(7,4-8,18)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(7,4-8,18)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(7,4-8,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(7,4-8,18)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fst(7,4-8,18)
         (forall ((@x6 Term))
          (! (implies
            (HasType
             @x6
             (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 uu___240 uu___239 @x0 @x1 @x2 @x4))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(7,4-8,18)
            (forall ((@x7 Term))
             (! (implies
               (HasType
                @x7
                (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 uu___240 uu___239 @x0 @x1 @x2 @x4))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fst(7,4-8,18)
               (forall ((@x8 Term))
                (! (implies
                  (HasType
                   @x8
                   (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 uu___239 uu___240 @x0 @x1 @x2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(7,4-8,18)
                  (forall ((@x9 Term))
                   (! (implies
                     (HasType
                      @x9
                      (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 uu___239 uu___240 @x0 @x1 @x2 @x3))
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(7,4-8,18)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(7,4-8,18)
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

; QUERY ID: (FStar.Bijection.bij_inv_nopat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___164 () Universe)
; universe local constant
(declare-fun uu___165 () Universe)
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
    :qid @kick_partial_app_e199b1e847d7621ede35884e219f200e))
  :named @kick_partial_app_e199b1e847d7621ede35884e219f200e))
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
    :qid @kick_partial_app_76890e74e0eaa9a11d4de0ca59c45f48))
  :named @kick_partial_app_76890e74e0eaa9a11d4de0ca59c45f48))



; Encoding query formula : forall (a: Type) (b: Type) (d: a =~ b) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). x == d.left (d.right x) ==> p pure_result) ==>
;     (forall (any_result: b).
;         d.right x == any_result ==>
;         (forall (pure_result: Prims.unit). x == d.left (d.right x) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_inv_fwd’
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
       (HasType @x0 (Tm_type uu___164))
       (HasType @x1 (Tm_type uu___165))
       (HasType @x2 (FStar.Bijection.op_Equals_Tilde uu___164 uu___165 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(13,4-13,33)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Bijection.fst(11,10-11,35); use=FStar.Bijection.fst(13,4-13,33)
              (or
               label_2
               ;; def=FStar.Bijection.fst(11,10-11,35); use=FStar.Bijection.fst(13,4-13,33)
               (=
                @x3
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___164 uu___165)
                    @x0)
                   @x1)
                  @x2)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___164 uu___165)
                     @x0)
                    @x1)
                   @x2)
                  @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(13,4-13,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(13,4-13,33)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(13,4-13,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(13,4-13,33)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(13,4-13,33)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 @x1)
             ;; def=FStar.Bijection.fst(5,50-13,33); use=FStar.Bijection.fst(13,4-13,33)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___164 uu___165)
                  @x0)
                 @x1)
                @x2)
               @x3)
              @x5))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(13,4-13,17)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 Prims.unit)
                ;; def=FStar.Bijection.fst(6,31-6,44); use=FStar.Bijection.fst(13,4-13,17)
                (=
                 @x3
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___164 uu___165)
                     @x0)
                    @x1)
                   @x2)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___164 uu___165)
                      @x0)
                     @x1)
                    @x2)
                   @x3))))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(13,4-13,17)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(13,4-13,17)
                (ApplyTT @x4 @x6)))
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

; QUERY ID: (FStar.Bijection.bij_inv_fwd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
    :qid @kick_partial_app_051455d6809d8ca9fa94372b10768673))
  :named @kick_partial_app_051455d6809d8ca9fa94372b10768673))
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
    :qid @kick_partial_app_fd433fd8e4192ea214a3ca87910b6a85))
  :named @kick_partial_app_fd433fd8e4192ea214a3ca87910b6a85))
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
     ;; def=FStar.Bijection.fsti(33,10-33,35); use=FStar.Bijection.fst(10,4-10,15)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___164 () Universe)
; universe local constant
(declare-fun uu___165 () Universe)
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
    :qid @kick_partial_app_76890e74e0eaa9a11d4de0ca59c45f48))
  :named @kick_partial_app_76890e74e0eaa9a11d4de0ca59c45f48))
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
    :qid @kick_partial_app_e199b1e847d7621ede35884e219f200e))
  :named @kick_partial_app_e199b1e847d7621ede35884e219f200e))



; Encoding query formula : forall (a: Type) (b: Type) (d: a =~ b) (y: b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). y == d.right (d.left y) ==> p pure_result) ==>
;     (forall (any_result: a).
;         d.left y == any_result ==>
;         (forall (pure_result: Prims.unit). d.right (d.left y) == y ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_inv_bk’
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
       (HasType @x0 (Tm_type uu___164))
       (HasType @x1 (Tm_type uu___165))
       (HasType @x2 (FStar.Bijection.op_Equals_Tilde uu___164 uu___165 @x0 @x1))
       (HasType @x3 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(18,4-18,32)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Bijection.fst(16,10-16,35); use=FStar.Bijection.fst(18,4-18,32)
              (or
               label_2
               ;; def=FStar.Bijection.fst(16,10-16,35); use=FStar.Bijection.fst(18,4-18,32)
               (=
                @x3
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___164 uu___165)
                    @x0)
                   @x1)
                  @x2)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___164 uu___165)
                     @x0)
                    @x1)
                   @x2)
                  @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(18,4-18,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(18,4-18,32)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(18,4-18,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(18,4-18,32)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(18,4-18,32)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 @x0)
             ;; def=FStar.Bijection.fst(5,44-18,30); use=FStar.Bijection.fst(18,4-18,32)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___164 uu___165)
                  @x0)
                 @x1)
                @x2)
               @x3)
              @x5))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(18,4-18,17)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 Prims.unit)
                ;; def=FStar.Bijection.fst(6,11-6,25); use=FStar.Bijection.fst(18,4-18,17)
                (=
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___164 uu___165)
                     @x0)
                    @x1)
                   @x2)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___164 uu___165)
                      @x0)
                     @x1)
                    @x2)
                   @x3))
                 @x3))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(18,4-18,17)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(18,4-18,17)
                (ApplyTT @x4 @x6)))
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

; QUERY ID: (FStar.Bijection.bij_inv_bk, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bijection.op_Greater_Greater (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Bijection.op_Less_Less (Universe Universe Term Term Term Term) Term)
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
    :qid @kick_partial_app_9dd477c145eb106f36dbcc9bc1f3be41))
  :named @kick_partial_app_9dd477c145eb106f36dbcc9bc1f3be41))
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
    :qid @kick_partial_app_f11e4297cf14436cf04150ab49aabe21))
  :named @kick_partial_app_f11e4297cf14436cf04150ab49aabe21))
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
     ;; def=FStar.Bijection.fsti(37,10-37,35); use=FStar.Bijection.fst(15,4-15,14)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___214 () Universe)
; universe local constant
(declare-fun uu___215 () Universe)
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
    :qid @kick_partial_app_4316ab8ecde6abd792ec6df072a97de7))
  :named @kick_partial_app_4316ab8ecde6abd792ec6df072a97de7))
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
    :qid @kick_partial_app_b7277bd0436ecf161112fa9b1b21db63))
  :named @kick_partial_app_b7277bd0436ecf161112fa9b1b21db63))










; Encoding query formula : forall (a: Type) (b: Type) (d: a =~ b) (x: a) (y: b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (x >> d == y <==> x == (y << d)) ==> p pure_result) ==>
;     (forall (b: Prims.squash (d.right (d.left y) == y))
;         (any_result: Prims.squash (d.right (d.left y) == y))
;         (b: Prims.squash (d.left (d.right x) == x))
;         (any_result: Prims.squash (d.left (d.right x) == x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inv_lemma_pat’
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
       (HasType @x0 (Tm_type uu___214))
       (HasType @x1 (Tm_type uu___215))
       (HasType @x2 (FStar.Bijection.op_Equals_Tilde uu___214 uu___215 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(23,4-24,18)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Bijection.fst(21,10-21,44); use=FStar.Bijection.fst(23,4-24,18)
              (or
               label_2
               ;; def=FStar.Bijection.fst(21,10-21,44); use=FStar.Bijection.fst(23,4-24,18)
               (iff
                ;; def=FStar.Bijection.fst(21,11-21,24); use=FStar.Bijection.fst(23,4-24,18)
                (= (FStar.Bijection.op_Greater_Greater uu___214 uu___215 @x0 @x1 @x3 @x2) @x4)
                ;; def=FStar.Bijection.fst(21,30-21,43); use=FStar.Bijection.fst(23,4-24,18)
                (= @x3 (FStar.Bijection.op_Less_Less uu___214 uu___215 @x0 @x1 @x4 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(23,4-24,18)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(23,4-24,18)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(23,4-24,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(23,4-24,18)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fst(23,4-24,18)
         (forall ((@x6 Term))
          (! (implies
            (HasType
             @x6
             (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 uu___215 uu___214 @x0 @x1 @x2 @x4))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(23,4-24,18)
            (forall ((@x7 Term))
             (! (implies
               (HasType
                @x7
                (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069 uu___215 uu___214 @x0 @x1 @x2 @x4))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fst(23,4-24,18)
               (forall ((@x8 Term))
                (! (implies
                  (HasType
                   @x8
                   (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 uu___214 uu___215 @x0 @x1 @x2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(23,4-24,18)
                  (forall ((@x9 Term))
                   (! (implies
                     (HasType
                      @x9
                      (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 uu___214 uu___215 @x0 @x1 @x2 @x3))
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(23,4-24,18)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(23,4-24,18)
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

; QUERY ID: (FStar.Bijection.inv_lemma_pat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bijection.oo (Universe Universe Universe Term Term Term Term Term) Term)
(declare-fun FStar.Bijection.oo@tok (Universe Universe Universe) Term)
(declare-fun Tm_abs_51504a7914c354287ba52771935b3a00 (Term Term Universe Universe Term Term) Term)
; g: (_: b -> Prims.GTot c) -> f: (_: a -> Prims.GTot b) -> _: a -> Prims.GTot c
(declare-fun Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac (Universe Universe Universe) Term)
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
    :qid @kick_partial_app_48d67c85804ce9a54a4c1bf6aedd05dd))
  :named @kick_partial_app_48d67c85804ce9a54a4c1bf6aedd05dd))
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
    :qid @kick_partial_app_7f5bf56cafac4e2421f3b71de1262478))
  :named @kick_partial_app_7f5bf56cafac4e2421f3b71de1262478))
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
;;; Fact-ids: Name FStar.Bijection.oo; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(10,4-10,6); use=FStar.Bijection.fsti(10,4-10,6)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.Bijection.oo@tok @u0 @u1 @u2)
     (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u0 @u1 @u2))
    :pattern ((FStar.Bijection.oo@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.Bijection.oo))
  :named function_token_typing_FStar.Bijection.oo))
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
     ;; def=FStar.Bijection.fsti(55,10-55,44); use=FStar.Bijection.fst(20,4-20,17)
     (iff
      ;; def=FStar.Bijection.fsti(55,11-55,24); use=FStar.Bijection.fst(20,4-20,17)
      (= (FStar.Bijection.op_Greater_Greater @u0 @u1 @x2 @x3 @x5 @x4) @x6)
      ;; def=FStar.Bijection.fsti(55,30-55,43); use=FStar.Bijection.fst(20,4-20,17)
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
; Name-token correspondence
;;; Fact-ids: Name FStar.Bijection.oo; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(10,4-10,6); use=FStar.Bijection.fsti(10,4-10,6)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.Bijection.fsti(10,4-10,6); use=FStar.Bijection.fsti(10,4-10,6)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Bijection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
        @x7)
       (FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Bijection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
         @x7))
      :pattern ((FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_FStar.Bijection.oo.1))
    :pattern ((FStar.Bijection.oo@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.Bijection.oo))
  :named token_correspondence_FStar.Bijection.oo))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___616 () Universe)
; universe local constant
(declare-fun uu___617 () Universe)
; universe local constant
(declare-fun uu___618 () Universe)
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
    :qid @kick_partial_app_96bbe9a8dcb908fafaa5920f61494c14))
  :named @kick_partial_app_96bbe9a8dcb908fafaa5920f61494c14))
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
    :qid @kick_partial_app_2ffb5ea4b385030cba598e1695f7c589))
  :named @kick_partial_app_2ffb5ea4b385030cba598e1695f7c589))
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
    :qid @kick_partial_app_d19c3346d30fa864972a6c5e3dd1b899))
  :named @kick_partial_app_d19c3346d30fa864972a6c5e3dd1b899))

(declare-fun
 Tm_refine_45b2ed643b04f51afc0d559392bffdd6
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(79,28-79,38)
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
     (Tm_refine_45b2ed643b04f51afc0d559392bffdd6 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_45b2ed643b04f51afc0d559392bffdd6 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_45b2ed643b04f51afc0d559392bffdd6))
  :named refinement_kinding_Tm_refine_45b2ed643b04f51afc0d559392bffdd6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(79,28-79,38)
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
      (Tm_refine_45b2ed643b04f51afc0d559392bffdd6 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(79,28-79,38)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u3) @x5) @x6)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u3) @x5) @x6)
          @x7)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u4 @u2) @x8) @x5)
           @x9)
          @x10)))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u4 @u2) @x8) @x5)
         @x9)
        @x10))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_45b2ed643b04f51afc0d559392bffdd6 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_45b2ed643b04f51afc0d559392bffdd6))
  :named refinement_interpretation_Tm_refine_45b2ed643b04f51afc0d559392bffdd6))
; haseq for Tm_refine_45b2ed643b04f51afc0d559392bffdd6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(79,28-79,38)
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
       (Tm_refine_45b2ed643b04f51afc0d559392bffdd6 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_45b2ed643b04f51afc0d559392bffdd6 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_45b2ed643b04f51afc0d559392bffdd6))
  :named haseqTm_refine_45b2ed643b04f51afc0d559392bffdd6))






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
    :qid @kick_partial_app_92794ca21ed3ca3a849ad1ad77d720af))
  :named @kick_partial_app_92794ca21ed3ca3a849ad1ad77d720af))

; kick_partial_app
;;; Fact-ids: 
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
     (FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Bijection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
      @x7))
    :pattern ((FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_482861d383c3b573628f5bbbd9b8a0a8))
  :named @kick_partial_app_482861d383c3b573628f5bbbd9b8a0a8))
; kick_partial_app
;;; Fact-ids: 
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
     (FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Bijection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
      @x7))
    :pattern ((FStar.Bijection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_0b0d0e31afe0bc32ae3a198851f5167c))
  :named @kick_partial_app_0b0d0e31afe0bc32ae3a198851f5167c))




(declare-fun
 Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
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
     (Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd))
  :named refinement_kinding_Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd))
; refinement_interpretation
;;; Fact-ids: 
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
      (Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(76,2-79,70)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Bijection.oo@tok @u3 @u4 @u2) @x5) @x6) @x7)
          (FStar.Bijection.__proj__Mkbijection__item__left @u2 @u4 @x7 @x6 @x8))
         (FStar.Bijection.__proj__Mkbijection__item__left @u4 @u3 @x6 @x5 @x9))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.Bijection.oo@tok @u2 @u4 @u3) @x7) @x6) @x5)
           (FStar.Bijection.__proj__Mkbijection__item__right @u4 @u3 @x6 @x5 @x9))
          (FStar.Bijection.__proj__Mkbijection__item__right @u2 @u4 @x7 @x6 @x8))
         @x10))
       @x10)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd))
  :named refinement_interpretation_Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd))
; haseq for Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd
;;; Fact-ids: 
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
       (Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd))
  :named haseqTm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd))
; x: a -> squash (oo ab.left bc.left (oo bc.right ab.right x) == x)
(declare-fun
 Tm_arrow_44a883715aabcab8f497ea36e9c7f08b
 (Term Universe Universe Universe Term Term Term Term)
 Term)
; kinding_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b
;;; Fact-ids: 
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
     (Tm_arrow_44a883715aabcab8f497ea36e9c7f08b @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_arrow_44a883715aabcab8f497ea36e9c7f08b @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type @u1)))
    :qid kinding_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b))
  :named kinding_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-74,16); use=FStar.Bijection.fsti(74,37-79,70)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_44a883715aabcab8f497ea36e9c7f08b @x2 @u3 @u4 @u5 @x6 @x7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_44a883715aabcab8f497ea36e9c7f08b @x2 @u3 @u4 @u5 @x6 @x7 @x8 @x9)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b))
  :named FStar.Bijection_pre_typing_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b))
; interpretation_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b
;;; Fact-ids: 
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
     (HasTypeZ @x0 (Tm_arrow_44a883715aabcab8f497ea36e9c7f08b @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.Bijection.fsti(25,22-74,16); use=FStar.Bijection.fsti(74,37-79,70)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 @x1)
         (HasType
          (ApplyTT @x0 @x9)
          (Tm_refine_0fa13a8cba2ec366a35e2ec6e1adaddd @u2 @u3 @u4 @x5 @x6 @x1 @x7 @x8 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Bijection_interpretation_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_44a883715aabcab8f497ea36e9c7f08b @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid FStar.Bijection_interpretation_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b))
  :named FStar.Bijection_interpretation_Tm_arrow_44a883715aabcab8f497ea36e9c7f08b))




(declare-fun
 Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(78,28-78,38)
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
     (Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c))
  :named refinement_kinding_Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(78,28-78,38)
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
      (Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(78,28-78,38)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u3 @u2) @x5) @x6)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u3 @u2) @x5) @x6)
          @x7)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u4) @x6) @x8)
           @x9)
          @x10)))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u4) @x6) @x8)
         @x9)
        @x10))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c))
  :named refinement_interpretation_Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c))
; haseq for Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(78,28-78,38)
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
       (Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_4b1d4b4fe78484bd8bac728c17145c0c))
  :named haseqTm_refine_4b1d4b4fe78484bd8bac728c17145c0c))












; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (ab: a =~ b) (bc: b =~ c).
;   (* - Could not prove post-condition *)
;   (forall (x: a).
;       (* - Could not prove post-condition *)
;       forall (b: Prims.squash (bc.left (bc.right (ab.right x)) == ab.right x))
;         (any_result: Prims.squash (bc.left (bc.right (ab.right x)) == ab.right x))
;         (b: Prims.squash (ab.left (ab.right x) == x)).
;         ab.left (ab.right x) == x ==>
;         FStar.Bijection.oo ab.left bc.left (FStar.Bijection.oo bc.right ab.right x) == x) /\
;   (forall (any_result:
;       (x: a
;           -> Prims.squash (FStar.Bijection.oo ab.left
;                   bc.left
;                   (FStar.Bijection.oo bc.right ab.right x) ==
;                 x)))
;       (x: c).
;       (* - Could not prove post-condition *)
;       forall (b: Prims.squash (ab.right (ab.left (bc.left x)) == bc.left x))
;         (any_result: Prims.squash (ab.right (ab.left (bc.left x)) == bc.left x))
;         (b: Prims.squash (bc.right (bc.left x) == x)).
;         bc.right (bc.left x) == x ==>
;         FStar.Bijection.oo bc.right ab.right (FStar.Bijection.oo ab.left bc.left x) == x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_comp’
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
       (HasType @x0 (Tm_type uu___616))
       (HasType @x1 (Tm_type uu___617))
       (HasType @x2 (Tm_type uu___618))
       (HasType @x3 (FStar.Bijection.op_Equals_Tilde uu___616 uu___617 @x0 @x1))
       (HasType @x4 (FStar.Bijection.op_Equals_Tilde uu___617 uu___618 @x1 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(76,2-79,70)
      (and
       ;; def=FStar.Bijection.fsti(76,2-79,70); use=FStar.Bijection.fsti(76,2-79,70)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x0)
          ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(79,25-79,68)
          (forall ((@x6 Term))
           (! (implies
             (HasType
              @x6
              (Tm_refine_45b2ed643b04f51afc0d559392bffdd6
               uu___617
               uu___618
               uu___616
               @x1
               @x2
               @x4
               @x0
               @x3
               @x5))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(79,25-79,68)
             (forall ((@x7 Term))
              (! (implies
                (HasType
                 @x7
                 (Tm_refine_45b2ed643b04f51afc0d559392bffdd6
                  uu___617
                  uu___618
                  uu___616
                  @x1
                  @x2
                  @x4
                  @x0
                  @x3
                  @x5))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(79,25-79,68)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType
                     @x8
                     (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004 uu___616 uu___617 @x0 @x1 @x3 @x5))
                    ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(79,56-79,66)
                    (=
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___616 uu___617)
                         @x0)
                        @x1)
                       @x3)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___616 uu___617)
                          @x0)
                         @x1)
                        @x3)
                       @x5))
                     @x5))
                   ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(79,53-79,68)
                   (or
                    label_1
                    ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(79,53-79,68)
                    (=
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT (FStar.Bijection.oo@tok uu___618 uu___617 uu___616) @x2)
                          @x1)
                         @x0)
                        (FStar.Bijection.__proj__Mkbijection__item__left
                         uu___616
                         uu___617
                         @x0
                         @x1
                         @x3))
                       (FStar.Bijection.__proj__Mkbijection__item__left
                        uu___617
                        uu___618
                        @x1
                        @x2
                        @x4))
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT (FStar.Bijection.oo@tok uu___616 uu___617 uu___618) @x0)
                           @x1)
                          @x2)
                         (FStar.Bijection.__proj__Mkbijection__item__right
                          uu___617
                          uu___618
                          @x1
                          @x2
                          @x4))
                        (FStar.Bijection.__proj__Mkbijection__item__right
                         uu___616
                         uu___617
                         @x0
                         @x1
                         @x3))
                       @x5))
                     @x5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(76,2-79,70)
       (forall ((@x5 Term))
        (! (implies
          (HasType
           @x5
           (Tm_arrow_44a883715aabcab8f497ea36e9c7f08b @x0 uu___616 uu___618 uu___617 @x2 @x1 @x3 @x4))
          ;; def=FStar.Bijection.fsti(76,2-79,70); use=FStar.Bijection.fsti(76,2-79,70)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 @x2)
             ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(78,25-78,67)
             (forall ((@x7 Term))
              (! (implies
                (HasType
                 @x7
                 (Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c
                  uu___617
                  uu___616
                  uu___618
                  @x0
                  @x1
                  @x3
                  @x2
                  @x4
                  @x6))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(78,25-78,67)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType
                    @x8
                    (Tm_refine_4b1d4b4fe78484bd8bac728c17145c0c
                     uu___617
                     uu___616
                     uu___618
                     @x0
                     @x1
                     @x3
                     @x2
                     @x4
                     @x6))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(78,25-78,67)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType
                        @x9
                        (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069
                         uu___618
                         uu___617
                         @x1
                         @x2
                         @x4
                         @x6))
                       ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(78,55-78,65)
                       (=
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___617 uu___618)
                            @x1)
                           @x2)
                          @x4)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___617 uu___618)
                             @x1)
                            @x2)
                           @x4)
                          @x6))
                        @x6))
                      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(78,52-78,67)
                      (or
                       label_2
                       ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(78,52-78,67)
                       (=
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT (FStar.Bijection.oo@tok uu___616 uu___617 uu___618) @x0)
                             @x1)
                            @x2)
                           (FStar.Bijection.__proj__Mkbijection__item__right
                            uu___617
                            uu___618
                            @x1
                            @x2
                            @x4))
                          (FStar.Bijection.__proj__Mkbijection__item__right
                           uu___616
                           uu___617
                           @x0
                           @x1
                           @x3))
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT (FStar.Bijection.oo@tok uu___618 uu___617 uu___616) @x2)
                              @x1)
                             @x0)
                            (FStar.Bijection.__proj__Mkbijection__item__left
                             uu___616
                             uu___617
                             @x0
                             @x1
                             @x3))
                           (FStar.Bijection.__proj__Mkbijection__item__left
                            uu___617
                            uu___618
                            @x1
                            @x2
                            @x4))
                          @x6))
                        @x6)))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.7)))
            :qid @query.6)))
         :qid @query.5))))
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

; QUERY ID: (FStar.Bijection.bij_comp, 1)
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
(declare-fun uu___193 () Universe)
; universe local constant
(declare-fun uu___194 () Universe)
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
    :qid @kick_partial_app_0392c5421526f84c40e3883830edad46))
  :named @kick_partial_app_0392c5421526f84c40e3883830edad46))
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
    :qid @kick_partial_app_23c1f3fd6582c93892f111636adb9729))
  :named @kick_partial_app_23c1f3fd6582c93892f111636adb9729))


(declare-fun Tm_refine_16e37de9d3444fcf76610fdbe57b4767 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(84,2-87,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_16e37de9d3444fcf76610fdbe57b4767 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_16e37de9d3444fcf76610fdbe57b4767 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_16e37de9d3444fcf76610fdbe57b4767))
  :named refinement_kinding_Tm_refine_16e37de9d3444fcf76610fdbe57b4767))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(84,2-87,29)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16e37de9d3444fcf76610fdbe57b4767 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(84,2-87,29)
      (=
       (FStar.Ghost.hide
        @u2
        @x4
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u3) @x4) @x5)
          @x6)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u3) @x4) @x5)
           @x6)
          (FStar.Ghost.reveal @u2 @x4 @x7))))
       @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_16e37de9d3444fcf76610fdbe57b4767 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_16e37de9d3444fcf76610fdbe57b4767))
  :named refinement_interpretation_Tm_refine_16e37de9d3444fcf76610fdbe57b4767))
; haseq for Tm_refine_16e37de9d3444fcf76610fdbe57b4767
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(84,2-87,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_16e37de9d3444fcf76610fdbe57b4767 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_16e37de9d3444fcf76610fdbe57b4767 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_16e37de9d3444fcf76610fdbe57b4767))
  :named haseqTm_refine_16e37de9d3444fcf76610fdbe57b4767))
; x: erased a -> squash (bij.left (bij.right x) == x)
(declare-fun Tm_arrow_0c0112c7b6530082a2c67061c33064e6 (Universe Term Universe Term Term) Term)
; kinding_Tm_arrow_0c0112c7b6530082a2c67061c33064e6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-84,28); use=FStar.Bijection.fsti(84,2-87,29)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_0c0112c7b6530082a2c67061c33064e6 @u0 @x1 @u2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_0c0112c7b6530082a2c67061c33064e6 @u0 @x1 @u2 @x3 @x4) (Tm_type @u0)))
    :qid kinding_Tm_arrow_0c0112c7b6530082a2c67061c33064e6))
  :named kinding_Tm_arrow_0c0112c7b6530082a2c67061c33064e6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-84,28); use=FStar.Bijection.fsti(84,2-87,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0c0112c7b6530082a2c67061c33064e6 @u2 @x3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0c0112c7b6530082a2c67061c33064e6 @u2 @x3 @u4 @x5 @x6)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_0c0112c7b6530082a2c67061c33064e6))
  :named FStar.Bijection_pre_typing_Tm_arrow_0c0112c7b6530082a2c67061c33064e6))
; interpretation_Tm_arrow_0c0112c7b6530082a2c67061c33064e6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-84,28); use=FStar.Bijection.fsti(84,2-87,29)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0c0112c7b6530082a2c67061c33064e6 @u1 @x2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Bijection.fsti(25,22-84,28); use=FStar.Bijection.fsti(84,2-87,29)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.Ghost.erased @u1 @x2))
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_16e37de9d3444fcf76610fdbe57b4767 @u1 @u3 @x2 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Bijection_interpretation_Tm_arrow_0c0112c7b6530082a2c67061c33064e6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0c0112c7b6530082a2c67061c33064e6 @u1 @x2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_arrow_0c0112c7b6530082a2c67061c33064e6))
  :named FStar.Bijection_interpretation_Tm_arrow_0c0112c7b6530082a2c67061c33064e6))


; Encoding query formula : forall (a: Type) (b: Type) (bij: a =~ b).
;   (* - Could not prove post-condition *)
;   (forall (_: FStar.Ghost.erased a).
;       (* - Could not prove post-condition *) bij.left (bij.right _) == _) /\
;   (forall (any_result: (x: FStar.Ghost.erased a -> Prims.squash (bij.left (bij.right x) == x)))
;       (_: FStar.Ghost.erased b).
;       (* - Could not prove post-condition *) bij.right (bij.left _) == _)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_erase’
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
       (HasType @x1 (Tm_type uu___194))
       (HasType @x2 (FStar.Bijection.op_Equals_Tilde uu___193 uu___194 @x0 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(84,2-87,29)
      (and
       ;; def=FStar.Bijection.fsti(84,2-87,29); use=FStar.Bijection.fsti(84,2-87,29)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (FStar.Ghost.erased uu___193 @x0))
          ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(87,25-87,27)
          (or
           label_1
           ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(87,25-87,27)
           (=
            (FStar.Ghost.hide
             uu___193
             @x0
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___193 uu___194) @x0)
                @x1)
               @x2)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___193 uu___194)
                  @x0)
                 @x1)
                @x2)
               (FStar.Ghost.reveal uu___193 @x0 @x3))))
            @x3)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(84,2-87,29)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_arrow_0c0112c7b6530082a2c67061c33064e6 uu___193 @x0 uu___194 @x1 @x2))
          ;; def=FStar.Bijection.fsti(84,2-87,29); use=FStar.Bijection.fsti(84,2-87,29)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (FStar.Ghost.erased uu___194 @x1))
             ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(86,25-86,27)
             (or
              label_2
              ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(86,25-86,27)
              (=
               (FStar.Ghost.hide
                uu___194
                @x1
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___193 uu___194)
                    @x0)
                   @x1)
                  @x2)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___193 uu___194)
                     @x0)
                    @x1)
                   @x2)
                  (FStar.Ghost.reveal uu___194 @x1 @x4))))
               @x4)))
            :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.bij_erase, 1)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___292 () Universe)
; universe local constant
(declare-fun uu___293 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ebdd20ed10e001df19ace369fd12d7d6 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(93,2-96,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_ebdd20ed10e001df19ace369fd12d7d6 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ebdd20ed10e001df19ace369fd12d7d6 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ebdd20ed10e001df19ace369fd12d7d6))
  :named refinement_kinding_Tm_refine_ebdd20ed10e001df19ace369fd12d7d6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(93,2-96,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebdd20ed10e001df19ace369fd12d7d6 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(93,2-96,29)
      (=
       (let
         ((@lb7
           (let ((@lb7 @x6))
            (FStar.Pervasives.Native.Mktuple2
             @u3
             @u2
             @x5
             @x4
             (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)
             (FStar.Pervasives.Native.Mktuple2_@_1 @lb7)))))
        (FStar.Pervasives.Native.Mktuple2
         @u2
         @u3
         @x4
         @x5
         (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)
         (FStar.Pervasives.Native.Mktuple2_@_1 @lb7)))
       @x6)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_ebdd20ed10e001df19ace369fd12d7d6 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_ebdd20ed10e001df19ace369fd12d7d6))
  :named refinement_interpretation_Tm_refine_ebdd20ed10e001df19ace369fd12d7d6))
; haseq for Tm_refine_ebdd20ed10e001df19ace369fd12d7d6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(93,2-96,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ebdd20ed10e001df19ace369fd12d7d6 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ebdd20ed10e001df19ace369fd12d7d6 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_ebdd20ed10e001df19ace369fd12d7d6))
  :named haseqTm_refine_ebdd20ed10e001df19ace369fd12d7d6))
; x: a & b   -> squash ((let y, x =             let x, y = x in             y, x           in           x, y) ==         x)
(declare-fun Tm_arrow_66838be20fd27911c7f06ba5237f22e9 (Universe Universe Term Term) Term)
; kinding_Tm_arrow_66838be20fd27911c7f06ba5237f22e9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(93,2-96,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_66838be20fd27911c7f06ba5237f22e9 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_66838be20fd27911c7f06ba5237f22e9 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_66838be20fd27911c7f06ba5237f22e9))
  :named kinding_Tm_arrow_66838be20fd27911c7f06ba5237f22e9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(93,2-96,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_66838be20fd27911c7f06ba5237f22e9 @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_66838be20fd27911c7f06ba5237f22e9 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_66838be20fd27911c7f06ba5237f22e9))
  :named FStar.Bijection_pre_typing_Tm_arrow_66838be20fd27911c7f06ba5237f22e9))
; interpretation_Tm_arrow_66838be20fd27911c7f06ba5237f22e9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(93,2-96,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_66838be20fd27911c7f06ba5237f22e9 @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(93,2-96,29)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_ebdd20ed10e001df19ace369fd12d7d6 @u1 @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_66838be20fd27911c7f06ba5237f22e9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_66838be20fd27911c7f06ba5237f22e9 @u1 @u2 @x3 @x4)))
    :qid FStar.Bijection_interpretation_Tm_arrow_66838be20fd27911c7f06ba5237f22e9))
  :named FStar.Bijection_interpretation_Tm_arrow_66838be20fd27911c7f06ba5237f22e9))
; Encoding query formula : forall (a: Type) (b: Type).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b ==>
;     (forall (return_val: Type).
;         return_val == b & a ==>
;         (forall (_: a & b).
;             (* - Could not prove post-condition *)
;             (let y, x =
;                 let x, y = _ in
;                 y, x
;               in
;               x, y) ==
;             _) /\
;         (forall (any_result:
;             (x: a & b
;                 -> Prims.squash ((let y, x =
;                           let x, y = x in
;                           y, x
;                         in
;                         x, y) ==
;                       x)))
;             (_: b & a).
;             (* - Could not prove post-condition *)
;             (let x, y =
;                 let y, x = _ in
;                 x, y
;               in
;               y, x) ==
;             _))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_flip_prod’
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
      (and (HasType @x0 (Tm_type uu___292)) (HasType @x1 (Tm_type uu___293)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(93,2-96,29)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type (U_max uu___292 uu___293)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(93,2-96,29)
          (= @x2 (FStar.Pervasives.Native.tuple2 uu___292 uu___293 @x0 @x1)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(93,2-96,29)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_type (U_max uu___292 uu___293)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(93,2-96,29)
             (= @x3 (FStar.Pervasives.Native.tuple2 uu___293 uu___292 @x1 @x0)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(93,2-96,29)
            (and
             ;; def=FStar.Bijection.fsti(93,2-96,29); use=FStar.Bijection.fsti(93,2-96,29)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (FStar.Pervasives.Native.tuple2 uu___292 uu___293 @x0 @x1))
                ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(96,25-96,27)
                (or
                 label_1
                 ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(96,25-96,27)
                 (=
                  (let
                    ((@lb5
                      (let ((@lb5 @x4))
                       (FStar.Pervasives.Native.Mktuple2
                        uu___293
                        uu___292
                        @x1
                        @x0
                        (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)
                        (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))))
                   (FStar.Pervasives.Native.Mktuple2
                    uu___292
                    uu___293
                    @x0
                    @x1
                    (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)
                    (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
                  @x4)))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(93,2-96,29)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (Tm_arrow_66838be20fd27911c7f06ba5237f22e9 uu___292 uu___293 @x0 @x1))
                ;; def=FStar.Bijection.fsti(93,2-96,29); use=FStar.Bijection.fsti(93,2-96,29)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 (FStar.Pervasives.Native.tuple2 uu___293 uu___292 @x1 @x0))
                   ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(95,25-95,27)
                   (or
                    label_2
                    ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(95,25-95,27)
                    (=
                     (let
                       ((@lb6
                         (let ((@lb6 @x5))
                          (FStar.Pervasives.Native.Mktuple2
                           uu___292
                           uu___293
                           @x0
                           @x1
                           (FStar.Pervasives.Native.Mktuple2_@_2 @lb6)
                           (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))))
                      (FStar.Pervasives.Native.Mktuple2
                       uu___293
                       uu___292
                       @x1
                       @x0
                       (FStar.Pervasives.Native.Mktuple2_@_2 @lb6)
                       (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))
                     @x5)))
                  :qid @query.5)))
               :qid @query.4))))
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

; QUERY ID: (FStar.Bijection.bij_flip_prod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
    :qid @kick_partial_app_92d40b12eb5132492c255b268272659f))
  :named @kick_partial_app_92d40b12eb5132492c255b268272659f))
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
    :qid @kick_partial_app_991f5d1acd39f035df67dced8bb17da1))
  :named @kick_partial_app_991f5d1acd39f035df67dced8bb17da1))
(push) ;; push{1
; universe local constant
(declare-fun uu___754 () Universe)
; universe local constant
(declare-fun uu___755 () Universe)
; universe local constant
(declare-fun uu___756 () Universe)
; universe local constant
(declare-fun uu___757 () Universe)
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
    :qid @kick_partial_app_2a539d14e7f6679c66d6f658bb5b4b9b))
  :named @kick_partial_app_2a539d14e7f6679c66d6f658bb5b4b9b))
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
    :qid @kick_partial_app_f52271697212667d92551e001c46aba9))
  :named @kick_partial_app_f52271697212667d92551e001c46aba9))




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
    :qid @kick_partial_app_1fc06d3dd731029eaa237aaeae99ecc9))
  :named @kick_partial_app_1fc06d3dd731029eaa237aaeae99ecc9))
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
    :qid @kick_partial_app_f286637f13244f36717e11fa65563e4f))
  :named @kick_partial_app_f286637f13244f36717e11fa65563e4f))











(declare-fun
 Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa
 (Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa))
  :named refinement_kinding_Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(101,2-108,40)
      (=
       (let
         ((@lb13
           (let ((@lb13 @x12))
            (FStar.Pervasives.Native.Mktuple2
             @u4
             @u5
             @x8
             @x10
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u4) @x6)
                @x8)
               @x9)
              (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u3 @u5) @x7)
                @x10)
               @x11)
              (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))))))
        (FStar.Pervasives.Native.Mktuple2
         @u2
         @u3
         @x6
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u4) @x6) @x8)
           @x9)
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u3 @u5) @x7) @x10)
           @x11)
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))))
       @x12)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid refinement_interpretation_Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa))
  :named refinement_interpretation_Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa))
; haseq for Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))))
    :qid haseqTm_refine_e1761b4b0f28cd971ac53f47d76ceeaa))
  :named haseqTm_refine_e1761b4b0f28cd971ac53f47d76ceeaa))
; x: a & c   -> squash ((let x, y =             let x, y = x in             ab.right x, cd.right y           in           ab.left x, cd.left y) ==         x)
(declare-fun
 Tm_arrow_7b10536fa9ca37c4d88c73013717fc65
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; kinding_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_7b10536fa9ca37c4d88c73013717fc65 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_7b10536fa9ca37c4d88c73013717fc65 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65))
  :named kinding_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_7b10536fa9ca37c4d88c73013717fc65 @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9 @x10 @x11))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_7b10536fa9ca37c4d88c73013717fc65 @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9 @x10 @x11)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65))
  :named FStar.Bijection_pre_typing_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65))
; interpretation_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_7b10536fa9ca37c4d88c73013717fc65 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x11)
          (Tm_refine_e1761b4b0f28cd971ac53f47d76ceeaa @u1 @u2 @u5 @u6 @x3 @x4 @x7 @x8 @x9 @x10 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid FStar.Bijection_interpretation_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_7b10536fa9ca37c4d88c73013717fc65 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid FStar.Bijection_interpretation_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65))
  :named FStar.Bijection_interpretation_Tm_arrow_7b10536fa9ca37c4d88c73013717fc65))















; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (d: Type) (ab: a =~ b) (cd: c =~ d).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & c ==>
;     (forall (return_val: Type).
;         return_val == b & d ==>
;         (forall (x: a & c).
;             (* - Could not prove post-condition *)
;             forall (b: a & c).
;               x == b ==>
;               (forall (b: a) (b: c).
;                   b == (b, b) ==>
;                   (forall (b: Prims.squash (ab.left (ab.right b) == b))
;                       (any_result: Prims.squash (ab.left (ab.right b) == b))
;                       (b: Prims.squash (cd.left (cd.right b) == b)).
;                       cd.left (cd.right b) == b ==>
;                       (let x, y =
;                           (let x, y = x in
;                             ab.right x, cd.right y)
;                           <:
;                           b & d
;                         in
;                         ab.left x, cd.left y) ==
;                       x))) /\
;         (forall (any_result:
;             (x: a & c
;                 -> Prims.squash ((let x, y =
;                           let x, y = x in
;                           ab.right x, cd.right y
;                         in
;                         ab.left x, cd.left y) ==
;                       x)))
;             (x: b & d).
;             (* - Could not prove post-condition *)
;             forall (b: b & d).
;               x == b ==>
;               (forall (b: b) (b: d).
;                   b == (b, b) ==>
;                   (forall (b: Prims.squash (ab.right (ab.left b) == b))
;                       (any_result: Prims.squash (ab.right (ab.left b) == b))
;                       (b: Prims.squash (cd.right (cd.left b) == b)).
;                       cd.right (cd.left b) == b ==>
;                       (let x, y =
;                           (let x, y = x in
;                             ab.left x, cd.left y)
;                           <:
;                           a & c
;                         in
;                         ab.right x, cd.right y) ==
;                       x))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_prod’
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
       (HasType @x0 (Tm_type uu___754))
       (HasType @x1 (Tm_type uu___755))
       (HasType @x2 (Tm_type uu___756))
       (HasType @x3 (Tm_type uu___757))
       (HasType @x4 (FStar.Bijection.op_Equals_Tilde uu___754 uu___755 @x0 @x1))
       (HasType @x5 (FStar.Bijection.op_Equals_Tilde uu___756 uu___757 @x2 @x3)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(101,2-108,40)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type (U_max uu___754 uu___756)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(101,2-108,40)
          (= @x6 (FStar.Pervasives.Native.tuple2 uu___754 uu___756 @x0 @x2)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(101,2-108,40)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max uu___755 uu___757)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(101,2-108,40)
             (= @x7 (FStar.Pervasives.Native.tuple2 uu___755 uu___757 @x1 @x3)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(101,2-108,40)
            (and
             ;; def=FStar.Bijection.fsti(101,2-108,40); use=FStar.Bijection.fsti(101,2-108,40)
             (forall ((@x8 Term))
              (! (implies
                (HasType @x8 (FStar.Pervasives.Native.tuple2 uu___754 uu___756 @x0 @x2))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(106,24-108,38)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 (FStar.Pervasives.Native.tuple2 uu___754 uu___756 @x0 @x2))
                    ;; def=FStar.Bijection.fsti(106,20-107,15); use=FStar.Bijection.fsti(107,9-107,20)
                    (= @x8 @x9))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(106,24-108,38)
                   (forall ((@x10 Term))
                    (! (implies
                      (HasType @x10 @x0)
                      ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(106,24-108,38)
                      (forall ((@x11 Term))
                       (! (implies
                         (and
                          (HasType @x11 @x2)
                          ;; def=FStar.Bijection.fsti(107,9-107,15); use=FStar.Bijection.fsti(107,9-107,15)
                          (=
                           @x9
                           (FStar.Pervasives.Native.Mktuple2 uu___754 uu___756 @x0 @x2 @x10 @x11)))
                         ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(106,24-108,38)
                         (forall ((@x12 Term))
                          (! (implies
                            (HasType
                             @x12
                             (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004
                              uu___754
                              uu___755
                              @x0
                              @x1
                              @x4
                              @x10))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(106,24-108,38)
                            (forall ((@x13 Term))
                             (! (implies
                               (HasType
                                @x13
                                (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004
                                 uu___754
                                 uu___755
                                 @x0
                                 @x1
                                 @x4
                                 @x10))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(106,24-108,38)
                               (forall ((@x14 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x14
                                    (Tm_refine_6c374fb37c3a2e5ba384f4dc8b772004
                                     uu___756
                                     uu___757
                                     @x2
                                     @x3
                                     @x5
                                     @x11))
                                   ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(108,25-108,35)
                                   (=
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                         uu___756
                                         uu___757)
                                        @x2)
                                       @x3)
                                      @x5)
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                          uu___756
                                          uu___757)
                                         @x2)
                                        @x3)
                                       @x5)
                                      @x11))
                                    @x11))
                                  ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(108,22-108,38)
                                  (or
                                   label_1
                                   ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(108,22-108,38)
                                   (=
                                    (let
                                      ((@lb15
                                        (let ((@lb15 @x8))
                                         (FStar.Pervasives.Native.Mktuple2
                                          uu___755
                                          uu___757
                                          @x1
                                          @x3
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                               uu___754
                                               uu___755)
                                              @x0)
                                             @x1)
                                            @x4)
                                           (FStar.Pervasives.Native.Mktuple2_@_1 @lb15))
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                               uu___756
                                               uu___757)
                                              @x2)
                                             @x3)
                                            @x5)
                                           (FStar.Pervasives.Native.Mktuple2_@_2 @lb15))))))
                                     (FStar.Pervasives.Native.Mktuple2
                                      uu___754
                                      uu___756
                                      @x0
                                      @x2
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                           uu___754
                                           uu___755)
                                          @x0)
                                         @x1)
                                        @x4)
                                       (FStar.Pervasives.Native.Mktuple2_@_1 @lb15))
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                           uu___756
                                           uu___757)
                                          @x2)
                                         @x3)
                                        @x5)
                                       (FStar.Pervasives.Native.Mktuple2_@_2 @lb15))))
                                    @x8)))
                                 :qid @query.9)))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(101,2-108,40)
             (forall ((@x8 Term))
              (! (implies
                (HasType
                 @x8
                 (Tm_arrow_7b10536fa9ca37c4d88c73013717fc65
                  uu___754
                  uu___756
                  @x0
                  @x2
                  uu___755
                  uu___757
                  @x1
                  @x4
                  @x3
                  @x5))
                ;; def=FStar.Bijection.fsti(101,2-108,40); use=FStar.Bijection.fsti(101,2-108,40)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 (FStar.Pervasives.Native.tuple2 uu___755 uu___757 @x1 @x3))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(103,24-105,38)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 (FStar.Pervasives.Native.tuple2 uu___755 uu___757 @x1 @x3))
                       ;; def=FStar.Bijection.fsti(103,20-104,15); use=FStar.Bijection.fsti(104,9-104,20)
                       (= @x9 @x10))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(103,24-105,38)
                      (forall ((@x11 Term))
                       (! (implies
                         (HasType @x11 @x1)
                         ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(103,24-105,38)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 @x3)
                             ;; def=FStar.Bijection.fsti(104,9-104,15); use=FStar.Bijection.fsti(104,9-104,15)
                             (=
                              @x10
                              (FStar.Pervasives.Native.Mktuple2 uu___755 uu___757 @x1 @x3 @x11 @x12)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(103,24-105,38)
                            (forall ((@x13 Term))
                             (! (implies
                               (HasType
                                @x13
                                (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069
                                 uu___755
                                 uu___754
                                 @x0
                                 @x1
                                 @x4
                                 @x11))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(103,24-105,38)
                               (forall ((@x14 Term))
                                (! (implies
                                  (HasType
                                   @x14
                                   (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069
                                    uu___755
                                    uu___754
                                    @x0
                                    @x1
                                    @x4
                                    @x11))
                                  ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(103,24-105,38)
                                  (forall ((@x15 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x15
                                       (Tm_refine_47ff2679a8a8ffdeaaf000fbb76d8069
                                        uu___757
                                        uu___756
                                        @x2
                                        @x3
                                        @x5
                                        @x12))
                                      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(105,25-105,35)
                                      (=
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                            uu___756
                                            uu___757)
                                           @x2)
                                          @x3)
                                         @x5)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                             uu___756
                                             uu___757)
                                            @x2)
                                           @x3)
                                          @x5)
                                         @x12))
                                       @x12))
                                     ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(105,22-105,38)
                                     (or
                                      label_2
                                      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(105,22-105,38)
                                      (=
                                       (let
                                         ((@lb16
                                           (let ((@lb16 @x9))
                                            (FStar.Pervasives.Native.Mktuple2
                                             uu___754
                                             uu___756
                                             @x0
                                             @x2
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                                  uu___754
                                                  uu___755)
                                                 @x0)
                                                @x1)
                                               @x4)
                                              (FStar.Pervasives.Native.Mktuple2_@_1 @lb16))
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                                  uu___756
                                                  uu___757)
                                                 @x2)
                                                @x3)
                                               @x5)
                                              (FStar.Pervasives.Native.Mktuple2_@_2 @lb16))))))
                                        (FStar.Pervasives.Native.Mktuple2
                                         uu___755
                                         uu___757
                                         @x1
                                         @x3
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                              uu___754
                                              uu___755)
                                             @x0)
                                            @x1)
                                           @x4)
                                          (FStar.Pervasives.Native.Mktuple2_@_1 @lb16))
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                              uu___756
                                              uu___757)
                                             @x2)
                                            @x3)
                                           @x5)
                                          (FStar.Pervasives.Native.Mktuple2_@_2 @lb16))))
                                       @x9)))
                                    :qid @query.17)))
                                 :qid @query.16)))
                              :qid @query.15)))
                           :qid @query.14)))
                        :qid @query.13)))
                     :qid @query.12)))
                  :qid @query.11)))
               :qid @query.10))))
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

; QUERY ID: (FStar.Bijection.bij_prod, 1)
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
(declare-fun FStar.Pervasives.uu___is_Inl (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.uu___is_Inr (Universe Universe Term Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
; _: FStar.Pervasives.either 'a 'b -> Prims.GTot (FStar.Pervasives.either 'c 'd)
(declare-fun
 Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
 (Universe Universe Term Term Universe Universe Term Term)
 Term)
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
    :qid @kick_partial_app_1634263d01c5583f076583c3f7be6f25))
  :named @kick_partial_app_1634263d01c5583f076583c3f7be6f25))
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
    :qid @kick_partial_app_29e3bbc7e5817497e463248719a1fdf0))
  :named @kick_partial_app_29e3bbc7e5817497e463248719a1fdf0))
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
    :qid @kick_partial_app_89e84c203bccfd2ff125736836eb7211))
  :named @kick_partial_app_89e84c203bccfd2ff125736836eb7211))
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
    :qid @kick_partial_app_aaf880678e98ba26193b3a8b67484bfa))
  :named @kick_partial_app_aaf880678e98ba26193b3a8b67484bfa))
; interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,18-69,30)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8))
     ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,18-69,30)
     (forall ((@x9 Term))
      (! (implies
        (HasType @x9 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
        (HasType (ApplyTT @x0 @x9) (FStar.Pervasives.either @u5 @u6 @x7 @x8)))
       :pattern ((ApplyTT @x0 @x9))
       :qid FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3.1)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8)))
    :qid FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
  :named FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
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
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inl; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inl @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inl))
  :named disc_equation_FStar.Pervasives.Inl))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inr @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inr))
  :named disc_equation_FStar.Pervasives.Inr))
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
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
; kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,18-69,30)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
     (Tm_type (U_max (U_max (U_max @u5 @u0) @u1) @u4)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u5 @u0) @u1) @u4))))
    :qid kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
  :named kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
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
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inl; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.uu___is_Inl))
  :named typing_FStar.Pervasives.uu___is_Inl))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.uu___is_Inr))
  :named typing_FStar.Pervasives.uu___is_Inr))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
(push) ;; push{1
; universe local constant
(declare-fun uu___481 () Universe)
; universe local constant
(declare-fun uu___482 () Universe)
; universe local constant
(declare-fun uu___483 () Universe)
; universe local constant
(declare-fun uu___484 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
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
    :qid @kick_partial_app_72c908bbc808205a2bc6ebc5c13943d7))
  :named @kick_partial_app_72c908bbc808205a2bc6ebc5c13943d7))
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
    :qid @kick_partial_app_5f0cbba264712ee479da07259a6c0618))
  :named @kick_partial_app_5f0cbba264712ee479da07259a6c0618))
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
    :qid @kick_partial_app_61efe168bc8e359354c9c8ea586ddaa2))
  :named @kick_partial_app_61efe168bc8e359354c9c8ea586ddaa2))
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
    :qid @kick_partial_app_15f85311cf3492a844f1fd39bd960292))
  :named @kick_partial_app_15f85311cf3492a844f1fd39bd960292))




(declare-fun
 Tm_refine_d1452864270dac7bee3fec340b9453f2
 (Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(114,2-121,29)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_refine_d1452864270dac7bee3fec340b9453f2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d1452864270dac7bee3fec340b9453f2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d1452864270dac7bee3fec340b9453f2))
  :named refinement_kinding_Tm_refine_d1452864270dac7bee3fec340b9453f2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(114,2-121,29)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_d1452864270dac7bee3fec340b9453f2 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(114,2-121,29)
      (=
       (let
         ((@lb13
           (let ((@lb13 @x12))
            (ite
             (is-FStar.Pervasives.Inl @lb13)
             (FStar.Pervasives.Inl
              @u4
              @u5
              @x8
              @x10
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u4) @x6)
                 @x8)
                @x9)
               (FStar.Pervasives.Inl_@v @lb13)))
             (ite
              (is-FStar.Pervasives.Inr @lb13)
              (FStar.Pervasives.Inr
               @u4
               @u5
               @x8
               @x10
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u3 @u5) @x7)
                  @x10)
                 @x11)
                (FStar.Pervasives.Inr_@v @lb13)))
              Tm_unit)))))
        (ite
         (is-FStar.Pervasives.Inl @lb13)
         (FStar.Pervasives.Inl
          @u2
          @u3
          @x6
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u4) @x6) @x8)
            @x9)
           (FStar.Pervasives.Inl_@v @lb13)))
         (ite
          (is-FStar.Pervasives.Inr @lb13)
          (FStar.Pervasives.Inr
           @u2
           @u3
           @x6
           @x7
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u3 @u5) @x7)
              @x10)
             @x11)
            (FStar.Pervasives.Inr_@v @lb13)))
          Tm_unit)))
       @x12)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_d1452864270dac7bee3fec340b9453f2 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid refinement_interpretation_Tm_refine_d1452864270dac7bee3fec340b9453f2))
  :named refinement_interpretation_Tm_refine_d1452864270dac7bee3fec340b9453f2))
; haseq for Tm_refine_d1452864270dac7bee3fec340b9453f2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(114,2-121,29)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_d1452864270dac7bee3fec340b9453f2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_d1452864270dac7bee3fec340b9453f2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))))
    :qid haseqTm_refine_d1452864270dac7bee3fec340b9453f2))
  :named haseqTm_refine_d1452864270dac7bee3fec340b9453f2))
; x: either a c   -> squash ((match             match x with             | FStar.Pervasives.Inl x -> Inl (ab.right x)             | FStar.Pervasives.Inr y -> Inr (cd.right y)           with           | FStar.Pervasives.Inl x -> Inl (ab.left x)           | FStar.Pervasives.Inr y -> Inr (cd.left y)) ==         x)
(declare-fun
 Tm_arrow_a5499469f24f47f4c00a4b1250605748
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; kinding_Tm_arrow_a5499469f24f47f4c00a4b1250605748
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Bijection.fsti(114,2-121,29)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_a5499469f24f47f4c00a4b1250605748 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_a5499469f24f47f4c00a4b1250605748 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_a5499469f24f47f4c00a4b1250605748))
  :named kinding_Tm_arrow_a5499469f24f47f4c00a4b1250605748))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Bijection.fsti(114,2-121,29)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_a5499469f24f47f4c00a4b1250605748 @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9 @x10 @x11))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_a5499469f24f47f4c00a4b1250605748 @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9 @x10 @x11)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_a5499469f24f47f4c00a4b1250605748))
  :named FStar.Bijection_pre_typing_Tm_arrow_a5499469f24f47f4c00a4b1250605748))
; interpretation_Tm_arrow_a5499469f24f47f4c00a4b1250605748
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Bijection.fsti(114,2-121,29)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_a5499469f24f47f4c00a4b1250605748 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (and
      ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Bijection.fsti(114,2-121,29)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x11)
          (Tm_refine_d1452864270dac7bee3fec340b9453f2 @u1 @u2 @u5 @u6 @x3 @x4 @x7 @x8 @x9 @x10 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid FStar.Bijection_interpretation_Tm_arrow_a5499469f24f47f4c00a4b1250605748.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_a5499469f24f47f4c00a4b1250605748 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid FStar.Bijection_interpretation_Tm_arrow_a5499469f24f47f4c00a4b1250605748))
  :named FStar.Bijection_interpretation_Tm_arrow_a5499469f24f47f4c00a4b1250605748))







(declare-fun
 Tm_abs_4d7696beddb10aa7446897253eb167b1
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; typing_Tm_abs_4d7696beddb10aa7446897253eb167b1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(117,19-119,30); use=FStar.Bijection.fsti(117,19-119,30)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_4d7696beddb10aa7446897253eb167b1 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7))
    :pattern ((Tm_abs_4d7696beddb10aa7446897253eb167b1 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_4d7696beddb10aa7446897253eb167b1))
  :named typing_Tm_abs_4d7696beddb10aa7446897253eb167b1))
; interpretation_Tm_abs_4d7696beddb10aa7446897253eb167b1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(117,19-119,30); use=FStar.Bijection.fsti(117,19-119,30)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_4d7696beddb10aa7446897253eb167b1 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     (let ((@lb11 @x0))
      (ite
       (is-FStar.Pervasives.Inl @lb11)
       (FStar.Pervasives.Inl
        @u5
        @u6
        @x7
        @x8
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u5 @u1) @x7) @x3)
          @x9)
         (FStar.Pervasives.Inl_@v @lb11)))
       (ite
        (is-FStar.Pervasives.Inr @lb11)
        (FStar.Pervasives.Inr
         @u5
         @u6
         @x7
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u6 @u2) @x8) @x4)
           @x10)
          (FStar.Pervasives.Inr_@v @lb11)))
        Tm_unit))))
    :pattern
     ((ApplyTT
       (Tm_abs_4d7696beddb10aa7446897253eb167b1 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_4d7696beddb10aa7446897253eb167b1))
  :named interpretation_Tm_abs_4d7696beddb10aa7446897253eb167b1))



(declare-fun
 Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; typing_Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(114,20-116,31); use=FStar.Bijection.fsti(114,20-116,31)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7))
    :pattern ((Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b))
  :named typing_Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b))
; interpretation_Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(114,20-116,31); use=FStar.Bijection.fsti(114,20-116,31)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     (let ((@lb11 @x0))
      (ite
       (is-FStar.Pervasives.Inl @lb11)
       (FStar.Pervasives.Inl
        @u5
        @u6
        @x7
        @x8
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u1 @u5) @x3) @x7)
          @x9)
         (FStar.Pervasives.Inl_@v @lb11)))
       (ite
        (is-FStar.Pervasives.Inr @lb11)
        (FStar.Pervasives.Inr
         @u5
         @u6
         @x7
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u6) @x4) @x8)
           @x10)
          (FStar.Pervasives.Inr_@v @lb11)))
        Tm_unit))))
    :pattern
     ((ApplyTT
       (Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b))
  :named interpretation_Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (d: Type) (ab: a =~ b) (cd: c =~ d).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == FStar.Pervasives.either a c ==>
;     (forall (return_val: Type).
;         return_val == FStar.Pervasives.either b d ==>
;         (forall (x: FStar.Pervasives.either a c).
;             (* - Could not prove post-condition *)
;             forall (k: Prims.pure_post (FStar.Pervasives.either b d)).
;               (forall (x: FStar.Pervasives.either b d). {:pattern Prims.guard_free (k x)} k x) ==>
;               ~(Inl? x) /\ ~(Inr? x) ==> Prims.l_False) /\
;         (forall (any_result:
;             (_: FStar.Pervasives.either a c -> Prims.GTot (FStar.Pervasives.either b d))).
;             (fun x ->
;                 (match x with
;                   | FStar.Pervasives.Inl x -> FStar.Pervasives.Inl (ab.right x)
;                   | FStar.Pervasives.Inr y -> FStar.Pervasives.Inr (cd.right y))
;                 <:
;                 FStar.Pervasives.either b d) ==
;             any_result ==>
;             (forall (x: FStar.Pervasives.either b d).
;                 (* - Could not prove post-condition *)
;                 forall (k: Prims.pure_post (FStar.Pervasives.either a c)).
;                   (forall (x: FStar.Pervasives.either a c). {:pattern Prims.guard_free (k x)} k x) ==>
;                   ~(Inl? x) /\ ~(Inr? x) ==> Prims.l_False) /\
;             (forall (any_result:
;                 (_: FStar.Pervasives.either b d -> Prims.GTot (FStar.Pervasives.either a c))).
;                 (fun x ->
;                     (match x with
;                       | FStar.Pervasives.Inl x -> FStar.Pervasives.Inl (ab.left x)
;                       | FStar.Pervasives.Inr y -> FStar.Pervasives.Inr (cd.left y))
;                     <:
;                     FStar.Pervasives.either a c) ==
;                 any_result ==>
;                 (forall (_: FStar.Pervasives.either a c).
;                     (* - Could not prove post-condition *)
;                     (match
;                         match _ with
;                         | FStar.Pervasives.Inl x -> FStar.Pervasives.Inl (ab.right x)
;                         | FStar.Pervasives.Inr y -> FStar.Pervasives.Inr (cd.right y)
;                       with
;                       | FStar.Pervasives.Inl x -> FStar.Pervasives.Inl (ab.left x)
;                       | FStar.Pervasives.Inr y -> FStar.Pervasives.Inr (cd.left y)) ==
;                     _) /\
;                 (forall (any_result:
;                     (x: FStar.Pervasives.either a c
;                         -> Prims.squash ((match
;                                   match x with
;                                   | FStar.Pervasives.Inl x -> FStar.Pervasives.Inl (ab.right x)
;                                   | FStar.Pervasives.Inr y -> FStar.Pervasives.Inr (cd.right y)
;                                 with
;                                 | FStar.Pervasives.Inl x -> FStar.Pervasives.Inl (ab.left x)
;                                 | FStar.Pervasives.Inr y -> FStar.Pervasives.Inr (cd.left y)) ==
;                               x)))
;                     (_: FStar.Pervasives.either b d).
;                     (* - Could not prove post-condition *)
;                     (match
;                         match _ with
;                         | FStar.Pervasives.Inl x -> FStar.Pervasives.Inl (ab.left x)
;                         | FStar.Pervasives.Inr y -> FStar.Pervasives.Inr (cd.left y)
;                       with
;                       | FStar.Pervasives.Inl x -> FStar.Pervasives.Inl (ab.right x)
;                       | FStar.Pervasives.Inr y -> FStar.Pervasives.Inr (cd.right y)) ==
;                     _))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_either’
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
       (HasType @x0 (Tm_type uu___481))
       (HasType @x1 (Tm_type uu___482))
       (HasType @x2 (Tm_type uu___483))
       (HasType @x3 (Tm_type uu___484))
       (HasType @x4 (FStar.Bijection.op_Equals_Tilde uu___481 uu___482 @x0 @x1))
       (HasType @x5 (FStar.Bijection.op_Equals_Tilde uu___483 uu___484 @x2 @x3)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(114,2-121,29)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type (U_max uu___481 uu___483)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(114,2-121,29)
          (= @x6 (FStar.Pervasives.either uu___481 uu___483 @x0 @x2)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(114,2-121,29)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max uu___482 uu___484)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(114,2-121,29)
             (= @x7 (FStar.Pervasives.either uu___482 uu___484 @x1 @x3)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(114,2-121,29)
            (and
             ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
             (forall ((@x8 Term))
              (! (implies
                (HasType @x8 (FStar.Pervasives.either uu___481 uu___483 @x0 @x2))
                ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType
                     @x9
                     (Prims.pure_post
                      (U_max uu___482 uu___484)
                      (FStar.Pervasives.either uu___482 uu___484 @x1 @x3)))
                    ;; def=Prims.fst(368,29-368,90); use=FStar.Bijection.fsti(114,20-116,31)
                    (forall ((@x10 Term))
                     (! ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(114,20-116,31)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(114,20-116,31)
                       (ApplyTT @x9 @x10))
                      :pattern ((ApplyTT @x9 @x10))
                      :qid @query.5))
                    ;; def=FStar.Bijection.fsti(114,15-114,16); use=FStar.Bijection.fsti(114,26-114,27)
                    (not
                     ;; def=FStar.Bijection.fsti(114,15-114,16); use=FStar.Bijection.fsti(114,26-114,27)
                     (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl uu___481 uu___483 @x0 @x2 @x8)))
                    ;; def=FStar.Bijection.fsti(114,15-114,16); use=FStar.Bijection.fsti(114,26-114,27)
                    (not
                     ;; def=FStar.Bijection.fsti(114,15-114,16); use=FStar.Bijection.fsti(114,26-114,27)
                     (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr uu___481 uu___483 @x0 @x2 @x8))))
                   label_1)
                  :qid @query.4)))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(114,2-121,29)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType
                  @x8
                  (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
                   uu___481
                   uu___483
                   @x0
                   @x2
                   uu___482
                   uu___484
                   @x1
                   @x3))
                 ;; def=FStar.Bijection.fsti(19,2-116,31); use=FStar.Bijection.fsti(114,2-121,29)
                 (=
                  (Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b
                   uu___481
                   uu___483
                   @x0
                   @x2
                   uu___482
                   uu___484
                   @x1
                   @x3
                   @x4
                   @x5)
                  @x8))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(114,2-121,29)
                (and
                 ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                 (forall ((@x9 Term))
                  (! (implies
                    (HasType @x9 (FStar.Pervasives.either uu___482 uu___484 @x1 @x3))
                    ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType
                         @x10
                         (Prims.pure_post
                          (U_max uu___481 uu___483)
                          (FStar.Pervasives.either uu___481 uu___483 @x0 @x2)))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.Bijection.fsti(117,19-119,30)
                        (forall ((@x11 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(117,19-119,30)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(117,19-119,30)
                           (ApplyTT @x10 @x11))
                          :pattern ((ApplyTT @x10 @x11))
                          :qid @query.9))
                        ;; def=FStar.Bijection.fsti(117,14-117,15); use=FStar.Bijection.fsti(117,25-117,26)
                        (not
                         ;; def=FStar.Bijection.fsti(117,14-117,15); use=FStar.Bijection.fsti(117,25-117,26)
                         (BoxBool_proj_0
                          (FStar.Pervasives.uu___is_Inl uu___482 uu___484 @x1 @x3 @x9)))
                        ;; def=FStar.Bijection.fsti(117,14-117,15); use=FStar.Bijection.fsti(117,25-117,26)
                        (not
                         ;; def=FStar.Bijection.fsti(117,14-117,15); use=FStar.Bijection.fsti(117,25-117,26)
                         (BoxBool_proj_0
                          (FStar.Pervasives.uu___is_Inr uu___482 uu___484 @x1 @x3 @x9))))
                       label_2)
                      :qid @query.8)))
                   :qid @query.7))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(114,2-121,29)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType
                      @x9
                      (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
                       uu___482
                       uu___484
                       @x1
                       @x3
                       uu___481
                       uu___483
                       @x0
                       @x2))
                     ;; def=FStar.Bijection.fsti(20,2-119,30); use=FStar.Bijection.fsti(114,2-121,29)
                     (=
                      (Tm_abs_4d7696beddb10aa7446897253eb167b1
                       uu___482
                       uu___484
                       @x1
                       @x3
                       uu___481
                       uu___483
                       @x0
                       @x2
                       @x4
                       @x5)
                      @x9))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(114,2-121,29)
                    (and
                     ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                     (forall ((@x10 Term))
                      (! (implies
                        (HasType @x10 (FStar.Pervasives.either uu___481 uu___483 @x0 @x2))
                        ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(120,25-120,27)
                        (or
                         label_3
                         ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(120,25-120,27)
                         (=
                          (let
                            ((@lb11
                              (let ((@lb11 @x10))
                               (ite
                                (is-FStar.Pervasives.Inl @lb11)
                                (FStar.Pervasives.Inl
                                 uu___482
                                 uu___484
                                 @x1
                                 @x3
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                      uu___481
                                      uu___482)
                                     @x0)
                                    @x1)
                                   @x4)
                                  (FStar.Pervasives.Inl_@v @lb11)))
                                (ite
                                 (is-FStar.Pervasives.Inr @lb11)
                                 (FStar.Pervasives.Inr
                                  uu___482
                                  uu___484
                                  @x1
                                  @x3
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                       uu___483
                                       uu___484)
                                      @x2)
                                     @x3)
                                    @x5)
                                   (FStar.Pervasives.Inr_@v @lb11)))
                                 Tm_unit)))))
                           (ite
                            (is-FStar.Pervasives.Inl @lb11)
                            (FStar.Pervasives.Inl
                             uu___481
                             uu___483
                             @x0
                             @x2
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                  uu___481
                                  uu___482)
                                 @x0)
                                @x1)
                               @x4)
                              (FStar.Pervasives.Inl_@v @lb11)))
                            (ite
                             (is-FStar.Pervasives.Inr @lb11)
                             (FStar.Pervasives.Inr
                              uu___481
                              uu___483
                              @x0
                              @x2
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                   uu___483
                                   uu___484)
                                  @x2)
                                 @x3)
                                @x5)
                               (FStar.Pervasives.Inr_@v @lb11)))
                             Tm_unit)))
                          @x10)))
                       :qid @query.11))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(114,2-121,29)
                     (forall ((@x10 Term))
                      (! (implies
                        (HasType
                         @x10
                         (Tm_arrow_a5499469f24f47f4c00a4b1250605748
                          uu___481
                          uu___483
                          @x0
                          @x2
                          uu___482
                          uu___484
                          @x1
                          @x4
                          @x3
                          @x5))
                        ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                        (forall ((@x11 Term))
                         (! (implies
                           (HasType @x11 (FStar.Pervasives.either uu___482 uu___484 @x1 @x3))
                           ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(121,25-121,27)
                           (or
                            label_4
                            ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(121,25-121,27)
                            (=
                             (let
                               ((@lb12
                                 (let ((@lb12 @x11))
                                  (ite
                                   (is-FStar.Pervasives.Inl @lb12)
                                   (FStar.Pervasives.Inl
                                    uu___481
                                    uu___483
                                    @x0
                                    @x2
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                         uu___481
                                         uu___482)
                                        @x0)
                                       @x1)
                                      @x4)
                                     (FStar.Pervasives.Inl_@v @lb12)))
                                   (ite
                                    (is-FStar.Pervasives.Inr @lb12)
                                    (FStar.Pervasives.Inr
                                     uu___481
                                     uu___483
                                     @x0
                                     @x2
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                          uu___483
                                          uu___484)
                                         @x2)
                                        @x3)
                                       @x5)
                                      (FStar.Pervasives.Inr_@v @lb12)))
                                    Tm_unit)))))
                              (ite
                               (is-FStar.Pervasives.Inl @lb12)
                               (FStar.Pervasives.Inl
                                uu___482
                                uu___484
                                @x1
                                @x3
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                     uu___481
                                     uu___482)
                                    @x0)
                                   @x1)
                                  @x4)
                                 (FStar.Pervasives.Inl_@v @lb12)))
                               (ite
                                (is-FStar.Pervasives.Inr @lb12)
                                (FStar.Pervasives.Inr
                                 uu___482
                                 uu___484
                                 @x1
                                 @x3
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                      uu___483
                                      uu___484)
                                     @x2)
                                    @x3)
                                   @x5)
                                  (FStar.Pervasives.Inr_@v @lb12)))
                                Tm_unit)))
                             @x11)))
                          :qid @query.13)))
                       :qid @query.12))))
                   :qid @query.10))))
               :qid @query.6))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.bij_either, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___357 () Universe)
; universe local constant
(declare-fun uu___358 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: either a b -> Prims.GTot (either b a)
(declare-fun Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 (Universe Universe Term Term) Term)
; kinding_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-586,28); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767))
  :named kinding_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-586,28); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_pre_typing_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767))
  :named FStar.Bijection_pre_typing_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767))
; interpretation_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-586,28); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 @u1 @u2 @x3 @x4))
     ;; def=FStar.Pervasives.fsti(585,18-586,28); use=FStar.Bijection.fsti(126,2-129,29)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (FStar.Pervasives.either @u2 @u1 @x4 @x3)))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.Bijection_interpretation_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 @u1 @u2 @x3 @x4)))
    :qid FStar.Bijection_interpretation_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767))
  :named FStar.Bijection_interpretation_Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767))

(declare-fun Tm_refine_a6ad80dd73983030e3379f5eccdfde69 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a6ad80dd73983030e3379f5eccdfde69 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a6ad80dd73983030e3379f5eccdfde69 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a6ad80dd73983030e3379f5eccdfde69))
  :named refinement_kinding_Tm_refine_a6ad80dd73983030e3379f5eccdfde69))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a6ad80dd73983030e3379f5eccdfde69 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(126,2-129,29)
      (=
       (let
         ((@lb7
           (let ((@lb7 @x6))
            (ite
             (is-FStar.Pervasives.Inl @lb7)
             (FStar.Pervasives.Inr @u3 @u2 @x5 @x4 (FStar.Pervasives.Inl_@v @lb7))
             (ite
              (is-FStar.Pervasives.Inr @lb7)
              (FStar.Pervasives.Inl @u3 @u2 @x5 @x4 (FStar.Pervasives.Inr_@v @lb7))
              Tm_unit)))))
        (ite
         (is-FStar.Pervasives.Inl @lb7)
         (FStar.Pervasives.Inr @u2 @u3 @x4 @x5 (FStar.Pervasives.Inl_@v @lb7))
         (ite
          (is-FStar.Pervasives.Inr @lb7)
          (FStar.Pervasives.Inl @u2 @u3 @x4 @x5 (FStar.Pervasives.Inr_@v @lb7))
          Tm_unit)))
       @x6)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a6ad80dd73983030e3379f5eccdfde69 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a6ad80dd73983030e3379f5eccdfde69))
  :named refinement_interpretation_Tm_refine_a6ad80dd73983030e3379f5eccdfde69))
; haseq for Tm_refine_a6ad80dd73983030e3379f5eccdfde69
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a6ad80dd73983030e3379f5eccdfde69 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a6ad80dd73983030e3379f5eccdfde69 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a6ad80dd73983030e3379f5eccdfde69))
  :named haseqTm_refine_a6ad80dd73983030e3379f5eccdfde69))
; x: either a b   -> squash ((match             match x with             | FStar.Pervasives.Inl x -> Inr x             | FStar.Pervasives.Inr y -> Inl y           with           | FStar.Pervasives.Inl x -> Inr x           | FStar.Pervasives.Inr y -> Inl y) ==         x)
(declare-fun Tm_arrow_fa930960cb72f5a0fb38af98690c7aba (Universe Universe Term Term) Term)
; kinding_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_fa930960cb72f5a0fb38af98690c7aba @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_fa930960cb72f5a0fb38af98690c7aba @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba))
  :named kinding_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fa930960cb72f5a0fb38af98690c7aba @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fa930960cb72f5a0fb38af98690c7aba @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba))
  :named FStar.Bijection_pre_typing_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba))
; interpretation_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Bijection.fsti(126,2-129,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fa930960cb72f5a0fb38af98690c7aba @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Bijection.fsti(126,2-129,29)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_a6ad80dd73983030e3379f5eccdfde69 @u1 @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fa930960cb72f5a0fb38af98690c7aba @u1 @u2 @x3 @x4)))
    :qid FStar.Bijection_interpretation_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba))
  :named FStar.Bijection_interpretation_Tm_arrow_fa930960cb72f5a0fb38af98690c7aba))

(declare-fun Tm_abs_ea632d98ff9b90efba319a93a1be10b8 (Universe Universe Term Term) Term)
; typing_Tm_abs_ea632d98ff9b90efba319a93a1be10b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(127,9-127,53); use=FStar.Bijection.fsti(127,9-127,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_ea632d98ff9b90efba319a93a1be10b8 @u0 @u1 @x2 @x3)
     (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_ea632d98ff9b90efba319a93a1be10b8 @u0 @u1 @x2 @x3))
    :qid typing_Tm_abs_ea632d98ff9b90efba319a93a1be10b8))
  :named typing_Tm_abs_ea632d98ff9b90efba319a93a1be10b8))
; interpretation_Tm_abs_ea632d98ff9b90efba319a93a1be10b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(127,9-127,53); use=FStar.Bijection.fsti(127,9-127,53)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_ea632d98ff9b90efba319a93a1be10b8 @u1 @u2 @x3 @x4) @x0)
     (let ((@lb5 @x0))
      (ite
       (is-FStar.Pervasives.Inl @lb5)
       (FStar.Pervasives.Inr @u2 @u1 @x4 @x3 (FStar.Pervasives.Inl_@v @lb5))
       (ite
        (is-FStar.Pervasives.Inr @lb5)
        (FStar.Pervasives.Inl @u2 @u1 @x4 @x3 (FStar.Pervasives.Inr_@v @lb5))
        Tm_unit))))
    :pattern ((ApplyTT (Tm_abs_ea632d98ff9b90efba319a93a1be10b8 @u1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_ea632d98ff9b90efba319a93a1be10b8))
  :named interpretation_Tm_abs_ea632d98ff9b90efba319a93a1be10b8))


; Encoding query formula : forall (a: Type) (b: Type).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == FStar.Pervasives.either a b ==>
;     (forall (return_val: Type).
;         return_val == FStar.Pervasives.either b a ==>
;         (forall (_: FStar.Pervasives.either a b).
;             (* - Could not prove post-condition *)
;             forall (k: Prims.pure_post (FStar.Pervasives.either b a)).
;               (forall (x: FStar.Pervasives.either b a). {:pattern Prims.guard_free (k x)} k x) ==>
;               ~(Inl? _) /\ ~(Inr? _) ==> Prims.l_False) /\
;         (forall (any_result:
;             (_: FStar.Pervasives.either a b -> Prims.GTot (FStar.Pervasives.either b a))).
;             (fun _ ->
;                 (match _ with
;                   | FStar.Pervasives.Inl x -> FStar.Pervasives.Inr x
;                   | FStar.Pervasives.Inr y -> FStar.Pervasives.Inl y)
;                 <:
;                 FStar.Pervasives.either b a) ==
;             any_result ==>
;             (forall (_: FStar.Pervasives.either b a).
;                 (* - Could not prove post-condition *)
;                 forall (k: Prims.pure_post (FStar.Pervasives.either a b)).
;                   (forall (x: FStar.Pervasives.either a b). {:pattern Prims.guard_free (k x)} k x) ==>
;                   ~(Inl? _) /\ ~(Inr? _) ==> Prims.l_False) /\
;             (forall (any_result:
;                 (_: FStar.Pervasives.either b a -> Prims.GTot (FStar.Pervasives.either a b))).
;                 (fun _ ->
;                     (match _ with
;                       | FStar.Pervasives.Inl x -> FStar.Pervasives.Inr x
;                       | FStar.Pervasives.Inr y -> FStar.Pervasives.Inl y)
;                     <:
;                     FStar.Pervasives.either a b) ==
;                 any_result ==>
;                 (forall (_: FStar.Pervasives.either a b).
;                     (* - Could not prove post-condition *)
;                     (match
;                         match _ with
;                         | FStar.Pervasives.Inl x -> FStar.Pervasives.Inr x
;                         | FStar.Pervasives.Inr y -> FStar.Pervasives.Inl y
;                       with
;                       | FStar.Pervasives.Inl x -> FStar.Pervasives.Inr x
;                       | FStar.Pervasives.Inr y -> FStar.Pervasives.Inl y) ==
;                     _) /\
;                 (forall (any_result:
;                     (x: FStar.Pervasives.either a b
;                         -> Prims.squash ((match
;                                   match x with
;                                   | FStar.Pervasives.Inl x -> FStar.Pervasives.Inr x
;                                   | FStar.Pervasives.Inr y -> FStar.Pervasives.Inl y
;                                 with
;                                 | FStar.Pervasives.Inl x -> FStar.Pervasives.Inr x
;                                 | FStar.Pervasives.Inr y -> FStar.Pervasives.Inl y) ==
;                               x)))
;                     (_: FStar.Pervasives.either b a).
;                     (* - Could not prove post-condition *)
;                     (match
;                         match _ with
;                         | FStar.Pervasives.Inl x -> FStar.Pervasives.Inr x
;                         | FStar.Pervasives.Inr y -> FStar.Pervasives.Inl y
;                       with
;                       | FStar.Pervasives.Inl x -> FStar.Pervasives.Inr x
;                       | FStar.Pervasives.Inr y -> FStar.Pervasives.Inl y) ==
;                     _))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_flip_sum’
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
      (and (HasType @x0 (Tm_type uu___357)) (HasType @x1 (Tm_type uu___358)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(126,2-129,29)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type (U_max uu___357 uu___358)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(126,2-129,29)
          (= @x2 (FStar.Pervasives.either uu___357 uu___358 @x0 @x1)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(126,2-129,29)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_type (U_max uu___357 uu___358)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(126,2-129,29)
             (= @x3 (FStar.Pervasives.either uu___358 uu___357 @x1 @x0)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(126,2-129,29)
            (and
             ;; def=FStar.Bijection.fsti(126,2-129,29); use=FStar.Bijection.fsti(126,2-129,29)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (FStar.Pervasives.either uu___357 uu___358 @x0 @x1))
                ;; def=FStar.Bijection.fsti(126,2-129,29); use=FStar.Bijection.fsti(126,2-129,29)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType
                     @x5
                     (Prims.pure_post
                      (U_max uu___357 uu___358)
                      (FStar.Pervasives.either uu___358 uu___357 @x1 @x0)))
                    ;; def=Prims.fst(368,29-368,90); use=FStar.Bijection.fsti(126,10-126,54)
                    (forall ((@x6 Term))
                     (! ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(126,10-126,54)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(126,10-126,54)
                       (ApplyTT @x5 @x6))
                      :pattern ((ApplyTT @x5 @x6))
                      :qid @query.5))
                    ;; def=FStar.Bijection.fsti(126,11-126,53); use=FStar.Bijection.fsti(126,11-126,53)
                    (not
                     ;; def=FStar.Bijection.fsti(126,11-126,53); use=FStar.Bijection.fsti(126,11-126,53)
                     (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl uu___357 uu___358 @x0 @x1 @x4)))
                    ;; def=FStar.Bijection.fsti(126,11-126,53); use=FStar.Bijection.fsti(126,11-126,53)
                    (not
                     ;; def=FStar.Bijection.fsti(126,11-126,53); use=FStar.Bijection.fsti(126,11-126,53)
                     (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr uu___357 uu___358 @x0 @x1 @x4))))
                   label_1)
                  :qid @query.4)))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(126,2-129,29)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType
                  @x4
                  (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 uu___357 uu___358 @x0 @x1))
                 ;; def=FStar.Bijection.fsti(19,2-126,54); use=FStar.Bijection.fsti(126,2-129,29)
                 (= (Tm_abs_ea632d98ff9b90efba319a93a1be10b8 uu___357 uu___358 @x0 @x1) @x4))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(126,2-129,29)
                (and
                 ;; def=FStar.Bijection.fsti(126,2-129,29); use=FStar.Bijection.fsti(126,2-129,29)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 (FStar.Pervasives.either uu___358 uu___357 @x1 @x0))
                    ;; def=FStar.Bijection.fsti(126,2-129,29); use=FStar.Bijection.fsti(126,2-129,29)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType
                         @x6
                         (Prims.pure_post
                          (U_max uu___357 uu___358)
                          (FStar.Pervasives.either uu___357 uu___358 @x0 @x1)))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.Bijection.fsti(127,9-127,53)
                        (forall ((@x7 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(127,9-127,53)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(127,9-127,53)
                           (ApplyTT @x6 @x7))
                          :pattern ((ApplyTT @x6 @x7))
                          :qid @query.9))
                        ;; def=FStar.Bijection.fsti(127,10-127,52); use=FStar.Bijection.fsti(127,10-127,52)
                        (not
                         ;; def=FStar.Bijection.fsti(127,10-127,52); use=FStar.Bijection.fsti(127,10-127,52)
                         (BoxBool_proj_0
                          (FStar.Pervasives.uu___is_Inl uu___358 uu___357 @x1 @x0 @x5)))
                        ;; def=FStar.Bijection.fsti(127,10-127,52); use=FStar.Bijection.fsti(127,10-127,52)
                        (not
                         ;; def=FStar.Bijection.fsti(127,10-127,52); use=FStar.Bijection.fsti(127,10-127,52)
                         (BoxBool_proj_0
                          (FStar.Pervasives.uu___is_Inr uu___358 uu___357 @x1 @x0 @x5))))
                       label_2)
                      :qid @query.8)))
                   :qid @query.7))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(126,2-129,29)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType
                      @x5
                      (Tm_ghost_arrow_9befe7648ca10ba653115a2e1f9a4767 uu___358 uu___357 @x1 @x0))
                     ;; def=FStar.Bijection.fsti(20,2-127,53); use=FStar.Bijection.fsti(126,2-129,29)
                     (= (Tm_abs_ea632d98ff9b90efba319a93a1be10b8 uu___358 uu___357 @x1 @x0) @x5))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(126,2-129,29)
                    (and
                     ;; def=FStar.Bijection.fsti(126,2-129,29); use=FStar.Bijection.fsti(126,2-129,29)
                     (forall ((@x6 Term))
                      (! (implies
                        (HasType @x6 (FStar.Pervasives.either uu___357 uu___358 @x0 @x1))
                        ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(129,25-129,27)
                        (or
                         label_3
                         ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(129,25-129,27)
                         (=
                          (let
                            ((@lb7
                              (let ((@lb7 @x6))
                               (ite
                                (is-FStar.Pervasives.Inl @lb7)
                                (FStar.Pervasives.Inr
                                 uu___358
                                 uu___357
                                 @x1
                                 @x0
                                 (FStar.Pervasives.Inl_@v @lb7))
                                (ite
                                 (is-FStar.Pervasives.Inr @lb7)
                                 (FStar.Pervasives.Inl
                                  uu___358
                                  uu___357
                                  @x1
                                  @x0
                                  (FStar.Pervasives.Inr_@v @lb7))
                                 Tm_unit)))))
                           (ite
                            (is-FStar.Pervasives.Inl @lb7)
                            (FStar.Pervasives.Inr
                             uu___357
                             uu___358
                             @x0
                             @x1
                             (FStar.Pervasives.Inl_@v @lb7))
                            (ite
                             (is-FStar.Pervasives.Inr @lb7)
                             (FStar.Pervasives.Inl
                              uu___357
                              uu___358
                              @x0
                              @x1
                              (FStar.Pervasives.Inr_@v @lb7))
                             Tm_unit)))
                          @x6)))
                       :qid @query.11))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(126,2-129,29)
                     (forall ((@x6 Term))
                      (! (implies
                        (HasType
                         @x6
                         (Tm_arrow_fa930960cb72f5a0fb38af98690c7aba uu___357 uu___358 @x0 @x1))
                        ;; def=FStar.Bijection.fsti(126,2-129,29); use=FStar.Bijection.fsti(126,2-129,29)
                        (forall ((@x7 Term))
                         (! (implies
                           (HasType @x7 (FStar.Pervasives.either uu___358 uu___357 @x1 @x0))
                           ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(128,25-128,27)
                           (or
                            label_4
                            ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(128,25-128,27)
                            (=
                             (let
                               ((@lb8
                                 (let ((@lb8 @x7))
                                  (ite
                                   (is-FStar.Pervasives.Inl @lb8)
                                   (FStar.Pervasives.Inr
                                    uu___357
                                    uu___358
                                    @x0
                                    @x1
                                    (FStar.Pervasives.Inl_@v @lb8))
                                   (ite
                                    (is-FStar.Pervasives.Inr @lb8)
                                    (FStar.Pervasives.Inl
                                     uu___357
                                     uu___358
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Inr_@v @lb8))
                                    Tm_unit)))))
                              (ite
                               (is-FStar.Pervasives.Inl @lb8)
                               (FStar.Pervasives.Inr
                                uu___358
                                uu___357
                                @x1
                                @x0
                                (FStar.Pervasives.Inl_@v @lb8))
                               (ite
                                (is-FStar.Pervasives.Inr @lb8)
                                (FStar.Pervasives.Inl
                                 uu___358
                                 uu___357
                                 @x1
                                 @x0
                                 (FStar.Pervasives.Inr_@v @lb8))
                                Tm_unit)))
                             @x7)))
                          :qid @query.13)))
                       :qid @query.12))))
                   :qid @query.10))))
               :qid @query.6))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.bij_flip_sum, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.fin (Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Tm_refine_a828023d3a7e4668dd6296b4c3d57fed (Term) Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for FStar.Fin.fin
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,4-40,7); use=FStar.Fin.fsti(40,4-40,7)
  (forall ((@x0 Term))
   (! (= (FStar.Fin.fin @x0) (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0))
    :pattern ((FStar.Fin.fin @x0))
    :qid equation_FStar.Fin.fin))
  :named equation_FStar.Fin.fin))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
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
; refinement kinding
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named refinement_kinding_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d022514f0b6d657ee56d7018b6656e86 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d022514f0b6d657ee56d7018b6656e86 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d022514f0b6d657ee56d7018b6656e86 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d022514f0b6d657ee56d7018b6656e86))
  :named refinement_kinding_Tm_refine_d022514f0b6d657ee56d7018b6656e86))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d022514f0b6d657ee56d7018b6656e86 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=Prims.fst(422,7-422,10)
      (= Tm_unit @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d022514f0b6d657ee56d7018b6656e86 @x2)))
    :qid refinement_interpretation_Tm_refine_d022514f0b6d657ee56d7018b6656e86))
  :named refinement_interpretation_Tm_refine_d022514f0b6d657ee56d7018b6656e86))
; haseq for Tm_refine_d022514f0b6d657ee56d7018b6656e86
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d022514f0b6d657ee56d7018b6656e86 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d022514f0b6d657ee56d7018b6656e86 @x0))))
    :qid haseqTm_refine_d022514f0b6d657ee56d7018b6656e86))
  :named haseqTm_refine_d022514f0b6d657ee56d7018b6656e86))
; x: unit -> squash (() == x)
(declare-fun Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8 () Term)
; kinding_Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8 (Tm_type U_zero))
  :named kinding_Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-134,21); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8))
    :qid FStar.Bijection_pre_typing_Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8))
  :named FStar.Bijection_pre_typing_Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8))
; interpretation_Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-134,21); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8)
     (and
      ;; def=FStar.Bijection.fsti(25,22-134,21); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.unit)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_d022514f0b6d657ee56d7018b6656e86 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Bijection_interpretation_Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8))
    :qid FStar.Bijection_interpretation_Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8))
  :named FStar.Bijection_interpretation_Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8))
; Encoding query formula : (forall (_: Prims.unit). (* - Could not prove post-condition *) () == _) /\
; (forall (any_result: (x: Prims.unit -> Prims.squash (() == x))) (_: FStar.Fin.fin 1).
;     (* - Could not prove post-condition *) 0 == _)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bij_unit_fin1’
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
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.unit)
       ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(136,25-136,27)
       (or
        label_1
        ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(136,25-136,27)
        (= Tm_unit @x0)))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_arrow_903f9e928b6ecbbecca6a7fd541582b8)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.Fin.fin (BoxInt 1)))
          ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(135,25-135,27)
          (or
           label_2
           ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(135,25-135,27)
           (= (BoxInt 0) @x1)))
         :qid @query.2)))
      :qid @query.1))))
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

; QUERY ID: (FStar.Bijection.bij_unit_fin1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (xy: FStar.Fin.fin n1 & FStar.Fin.fin n2).
;     (* - Could not prove post-condition *) 0 <= xy._1 * n2 + xy._2 /\ xy._1 * n2 + xy._2 < n1 * n2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let prod_right’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=FStar.Bijection.fsti(144,2-144,32); use=FStar.Bijection.fsti(144,2-144,32)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
         ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Bijection.fsti(144,12-144,32)
         (and
          ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(144,12-144,32)
          (or
           label_1
           ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(144,12-144,32)
           (<=
            (BoxInt_proj_0 (BoxInt 0))
            (BoxInt_proj_0
             (Prims.op_Addition
              (Prims.op_Star
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                U_zero
                U_zero
                (FStar.Fin.fin @x0)
                (FStar.Fin.fin @x1)
                @x2)
               @x1)
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               (FStar.Fin.fin @x0)
               (FStar.Fin.fin @x1)
               @x2)))))
          ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(144,12-144,32)
          (or
           label_2
           ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(144,12-144,32)
           (<
            (BoxInt_proj_0
             (Prims.op_Addition
              (Prims.op_Star
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                U_zero
                U_zero
                (FStar.Fin.fin @x0)
                (FStar.Fin.fin @x1)
                @x2)
               @x1)
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               (FStar.Fin.fin @x0)
               (FStar.Fin.fin @x1)
               @x2)))
            (BoxInt_proj_0 (Prims.op_Star @x0 @x1))))))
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

; QUERY ID: (FStar.Bijection.prod_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (i: FStar.Fin.fin (n1 * n2)).
;     (* - Could not prove post-condition *)
;     (n2 >= 0 ==> n2 <> 0) /\
;     (forall (any_result: Prims.nat).
;         n2 == any_result ==>
;         (forall (any_result: Prims.int).
;             i / n2 == any_result ==>
;             0 <= i / n2 /\ i / n2 < n1 /\
;             (forall (return_val: FStar.Fin.fin n1).
;                 return_val == i / n2 ==>
;                 i / n2 == return_val ==>
;                 (n2 >= 0 ==> n2 <> 0) /\
;                 (forall (any_result: Prims.nat).
;                     n2 == any_result ==>
;                     (forall (any_result: Prims.int).
;                         i % n2 == any_result ==> 0 <= i % n2 /\ i % n2 < n2)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let prod_left’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=FStar.Bijection.fsti(149,2-149,27); use=FStar.Bijection.fsti(149,2-149,27)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.Fin.fin (Prims.op_Star @x0 @x1)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(149,11-149,27)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.Bijection.fsti(149,16-149,18)
           (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(648,22-648,28); use=FStar.Bijection.fsti(149,16-149,18)
           (or
            label_1
            ;; def=Prims.fst(648,22-648,28); use=FStar.Bijection.fsti(149,16-149,18)
            (not (= @x1 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(149,11-149,27)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.nat)
              ;; def=FStar.Bijection.fsti(149,11-149,27); use=FStar.Bijection.fsti(149,11-149,27)
              (= @x1 @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(149,11-149,27)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.int)
                 ;; def=FStar.Bijection.fsti(148,47-149,18); use=FStar.Bijection.fsti(149,11-149,27)
                 (= (Prims.op_Division @x2 @x1) @x4))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(149,11-149,27)
                (and
                 ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(149,12-149,18)
                 (or
                  label_2
                  ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(149,12-149,18)
                  (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (Prims.op_Division @x2 @x1))))
                 ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(149,12-149,18)
                 (or
                  label_3
                  ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(149,12-149,18)
                  (< (BoxInt_proj_0 (Prims.op_Division @x2 @x1)) (BoxInt_proj_0 @x0)))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(149,11-149,27)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.Fin.fin @x0))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(149,11-149,27)
                     (= @x5 (Prims.op_Division @x2 @x1))
                     ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Bijection.fsti(149,11-149,27)
                     (= (Prims.op_Division @x2 @x1) @x5))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(149,11-149,27)
                    (and
                     (implies
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Bijection.fsti(149,24-149,26)
                      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(648,22-648,28); use=FStar.Bijection.fsti(149,24-149,26)
                      (or
                       label_4
                       ;; def=Prims.fst(648,22-648,28); use=FStar.Bijection.fsti(149,24-149,26)
                       (not (= @x1 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(149,11-149,27)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.nat)
                         ;; def=FStar.Bijection.fsti(149,11-149,27); use=FStar.Bijection.fsti(149,11-149,27)
                         (= @x1 @x6))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(149,11-149,27)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Prims.int)
                            ;; def=FStar.Bijection.fsti(148,56-149,26); use=FStar.Bijection.fsti(149,11-149,27)
                            (= (Prims.op_Modulus @x2 @x1) @x7))
                           ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Bijection.fsti(149,20-149,26)
                           (and
                            ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(149,20-149,26)
                            (or
                             label_5
                             ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(149,20-149,26)
                             (<=
                              (BoxInt_proj_0 (BoxInt 0))
                              (BoxInt_proj_0 (Prims.op_Modulus @x2 @x1))))
                            ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(149,20-149,26)
                            (or
                             label_6
                             ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(149,20-149,26)
                             (< (BoxInt_proj_0 (Prims.op_Modulus @x2 @x1)) (BoxInt_proj_0 @x1)))))
                          :qid @query.6)))
                       :qid @query.5))))
                   :qid @query.4))))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (FStar.Bijection.prod_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(154,2-157,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1))
  :named refinement_kinding_Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(154,2-157,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(154,2-157,29)
      (=
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        (FStar.Fin.fin @x2)
        (FStar.Fin.fin @x3)
        (Prims.op_Division
         (Prims.op_Addition
          (Prims.op_Star
           (FStar.Pervasives.Native.__proj__Mktuple2__item___1
            U_zero
            U_zero
            (FStar.Fin.fin @x2)
            (FStar.Fin.fin @x3)
            @x4)
           @x3)
          (FStar.Pervasives.Native.__proj__Mktuple2__item___2
           U_zero
           U_zero
           (FStar.Fin.fin @x2)
           (FStar.Fin.fin @x3)
           @x4))
         @x3)
        (Prims.op_Modulus
         (Prims.op_Addition
          (Prims.op_Star
           (FStar.Pervasives.Native.__proj__Mktuple2__item___1
            U_zero
            U_zero
            (FStar.Fin.fin @x2)
            (FStar.Fin.fin @x3)
            @x4)
           @x3)
          (FStar.Pervasives.Native.__proj__Mktuple2__item___2
           U_zero
           U_zero
           (FStar.Fin.fin @x2)
           (FStar.Fin.fin @x3)
           @x4))
         @x3))
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1))
  :named refinement_interpretation_Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1))
; haseq for Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(154,2-157,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1 @x0 @x1 @x2))))
    :qid haseqTm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1))
  :named haseqTm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1))
; x: fin n1 & fin n2 -> squash (((x._1 * n2 + x._2) / n2, (x._1 * n2 + x._2) % n2) == x)
(declare-fun Tm_arrow_25919d43fbbf7879daa6d1992fff87fe (Term Term) Term)
; kinding_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-152,51); use=FStar.Bijection.fsti(154,2-157,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe))
  :named kinding_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-152,51); use=FStar.Bijection.fsti(154,2-157,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x2 @x3)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe))
  :named FStar.Bijection_pre_typing_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe))
; interpretation_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-152,51); use=FStar.Bijection.fsti(154,2-157,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x1 @x2))
     (and
      ;; def=FStar.Bijection.fsti(25,22-152,51); use=FStar.Bijection.fsti(154,2-157,29)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.Fin.fin @x1) (FStar.Fin.fin @x2)))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_8ecb89e800cf3d3e5ed2171e3c1ee6f1 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x1 @x2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe))
  :named FStar.Bijection_interpretation_Tm_arrow_25919d43fbbf7879daa6d1992fff87fe))
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat).
;   (* - Could not prove post-condition *)
;   (forall (_: FStar.Fin.fin n1 & FStar.Fin.fin n2).
;       (* - Could not prove post-condition *) ((_._1 * n2 + _._2) / n2, (_._1 * n2 + _._2) % n2) == _
;   ) /\
;   (forall (any_result:
;       (x: FStar.Fin.fin n1 & FStar.Fin.fin n2
;           -> Prims.squash (((x._1 * n2 + x._2) / n2, (x._1 * n2 + x._2) % n2) == x)))
;       (_: FStar.Fin.fin (n1 * n2)).
;       (* - Could not prove post-condition *) (_ / n2, _ % n2)._1 * n2 + (_ / n2, _ % n2)._2 == _)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_nat_prod’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(154,2-157,29)
      (and
       ;; def=FStar.Bijection.fsti(154,2-157,29); use=FStar.Bijection.fsti(154,2-157,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType
           @x2
           (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
          ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(157,25-157,27)
          (or
           label_1
           ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(157,25-157,27)
           (=
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             (FStar.Fin.fin @x0)
             (FStar.Fin.fin @x1)
             (Prims.op_Division
              (Prims.op_Addition
               (Prims.op_Star
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 @x2)
                @x1)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                (FStar.Fin.fin @x0)
                (FStar.Fin.fin @x1)
                @x2))
              @x1)
             (Prims.op_Modulus
              (Prims.op_Addition
               (Prims.op_Star
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 @x2)
                @x1)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                (FStar.Fin.fin @x0)
                (FStar.Fin.fin @x1)
                @x2))
              @x1))
            @x2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(154,2-157,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x0 @x1))
          ;; def=FStar.Bijection.fsti(154,2-157,29); use=FStar.Bijection.fsti(154,2-157,29)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (FStar.Fin.fin (Prims.op_Star @x0 @x1)))
             ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(156,25-156,27)
             (or
              label_2
              ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(156,25-156,27)
              (=
               (Prims.op_Addition
                (Prims.op_Star
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   U_zero
                   (FStar.Fin.fin @x0)
                   (FStar.Fin.fin @x1)
                   (Prims.op_Division @x3 @x1)
                   (Prims.op_Modulus @x3 @x1)))
                 @x1)
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  (Prims.op_Division @x3 @x1)
                  (Prims.op_Modulus @x3 @x1))))
               @x3)))
            :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.bij_nat_prod, 1)
; STATUS: unknown because canceled
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(154,2-157,29)
      (and
       ;; def=FStar.Bijection.fsti(154,2-157,29); use=FStar.Bijection.fsti(154,2-157,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType
           @x2
           (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
          ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(157,25-157,27)
          (or
           label_1
           ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(157,25-157,27)
           (=
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             (FStar.Fin.fin @x0)
             (FStar.Fin.fin @x1)
             (Prims.op_Division
              (Prims.op_Addition
               (Prims.op_Star
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 @x2)
                @x1)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                (FStar.Fin.fin @x0)
                (FStar.Fin.fin @x1)
                @x2))
              @x1)
             (Prims.op_Modulus
              (Prims.op_Addition
               (Prims.op_Star
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 @x2)
                @x1)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                (FStar.Fin.fin @x0)
                (FStar.Fin.fin @x1)
                @x2))
              @x1))
            @x2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(154,2-157,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x0 @x1))
          ;; def=FStar.Bijection.fsti(154,2-157,29); use=FStar.Bijection.fsti(154,2-157,29)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (FStar.Fin.fin (Prims.op_Star @x0 @x1)))
             ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(156,25-156,27)
             (or
              label_2
              ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(156,25-156,27)
              (=
               (Prims.op_Addition
                (Prims.op_Star
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   U_zero
                   (FStar.Fin.fin @x0)
                   (FStar.Fin.fin @x1)
                   (Prims.op_Division @x3 @x1)
                   (Prims.op_Modulus @x3 @x1)))
                 @x1)
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  (Prims.op_Division @x3 @x1)
                  (Prims.op_Modulus @x3 @x1))))
               @x3)))
            :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.bij_nat_prod, 1)
; STATUS: unknown because (incomplete (theory arithmetic))
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='4' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel ZFuel))))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(154,2-157,29)
      (and
       ;; def=FStar.Bijection.fsti(154,2-157,29); use=FStar.Bijection.fsti(154,2-157,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType
           @x2
           (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
          ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(157,25-157,27)
          (or
           label_1
           ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(157,25-157,27)
           (=
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             (FStar.Fin.fin @x0)
             (FStar.Fin.fin @x1)
             (Prims.op_Division
              (Prims.op_Addition
               (Prims.op_Star
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 @x2)
                @x1)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                (FStar.Fin.fin @x0)
                (FStar.Fin.fin @x1)
                @x2))
              @x1)
             (Prims.op_Modulus
              (Prims.op_Addition
               (Prims.op_Star
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 @x2)
                @x1)
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                U_zero
                U_zero
                (FStar.Fin.fin @x0)
                (FStar.Fin.fin @x1)
                @x2))
              @x1))
            @x2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(154,2-157,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (Tm_arrow_25919d43fbbf7879daa6d1992fff87fe @x0 @x1))
          ;; def=FStar.Bijection.fsti(154,2-157,29); use=FStar.Bijection.fsti(154,2-157,29)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (FStar.Fin.fin (Prims.op_Star @x0 @x1)))
             ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(156,25-156,27)
             (or
              label_2
              ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(156,25-156,27)
              (=
               (Prims.op_Addition
                (Prims.op_Star
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   U_zero
                   (FStar.Fin.fin @x0)
                   (FStar.Fin.fin @x1)
                   (Prims.op_Division @x3 @x1)
                   (Prims.op_Modulus @x3 @x1)))
                 @x1)
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  (Prims.op_Division @x3 @x1)
                  (Prims.op_Modulus @x3 @x1))))
               @x3)))
            :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.bij_nat_prod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Functions.is_inj (Universe Universe Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Tm_abs_595f139d091b49f00427621a6c2c3958 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a (Term Universe Universe Term Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
    :qid @kick_partial_app_371970e861a9084e70a8c97b9818cf2e))
  :named @kick_partial_app_371970e861a9084e70a8c97b9818cf2e))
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
    :qid @kick_partial_app_a05e8a72b08c03cc075f30f378b50a26))
  :named @kick_partial_app_a05e8a72b08c03cc075f30f378b50a26))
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
    :qid @kick_partial_app_cf85db6840cefd5d94ade3e46b1fdd71))
  :named @kick_partial_app_cf85db6840cefd5d94ade3e46b1fdd71))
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
    :qid @kick_partial_app_e9063625eb59a60d9a00e0c7730906e9))
  :named @kick_partial_app_e9063625eb59a60d9a00e0c7730906e9))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat) (bij: FStar.Fin.fin n1 =~ FStar.Fin.fin n2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). n1 == n2 ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)}
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)}
;                     (forall (any_result: Prims.unit). p any_result) ==> k x) ==>
;                 (n1 < n2 == true ==>
;                   n1 < n2 /\
;                   (forall (any_result: Prims.nat).
;                       n1 == any_result ==>
;                       (forall (pure_result: Prims.unit).
;                           ~(FStar.Functions.is_inj bij.left) ==> k pure_result))) /\
;                 (~(n1 < n2 = true) ==>
;                   (forall (b: Prims.bool).
;                       n1 < n2 == b ==> (forall (any_result: Prims.unit). k any_result)))) ==>
;             k x) ==>
;         (n1 > n2 == true ==>
;           n2 < n1 /\
;           (forall (any_result: Prims.nat).
;               n2 == any_result ==>
;               (forall (pure_result: Prims.unit).
;                   ~(FStar.Functions.is_inj bij.right) ==> k pure_result))) /\
;         (~(n1 > n2 = true) ==>
;           (forall (b: Prims.bool). n1 > n2 == b ==> (forall (any_result: Prims.unit). k any_result))
;         ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __bij_cardinal’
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
       (HasType
        @x2
        (FStar.Bijection.op_Equals_Tilde U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(28,2-30,4)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Bijection.fst(27,10-27,20); use=FStar.Bijection.fst(28,2-30,4)
              (or
               label_2
               ;; def=FStar.Bijection.fst(27,10-27,20); use=FStar.Bijection.fst(28,2-30,4)
               (= @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(28,2-30,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(28,2-30,4)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(28,2-30,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(28,2-30,4)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.Bijection.fst(28,2-30,4)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Bijection.fst(28,2-30,4)
             (forall ((@x5 Term))
              (! (implies
                ;; def=Prims.fst(368,4-368,99); use=FStar.Bijection.fst(28,2-30,4)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                    ;; def=Prims.fst(368,4-368,99); use=FStar.Bijection.fst(28,2-30,4)
                    (forall ((@x7 Term))
                     (! (implies
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(28,2-30,4)
                       (forall ((@x8 Term))
                        (! (implies
                          (HasType @x8 Prims.unit)
                          ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(28,2-30,4)
                          (Valid
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(28,2-30,4)
                           (ApplyTT @x3 @x8)))
                         :qid @query.7))
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fst(28,2-30,4)
                       (Valid
                        ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fst(28,2-30,4)
                        (ApplyTT @x6 @x7)))
                      :weight 0
                      :pattern ((ApplyTT @x6 @x7))
                      :qid @query.6)))
                   ;; def=Prims.fst(355,2-355,39); use=FStar.Bijection.fst(28,2-30,4)
                   (and
                    (implies
                     ;; def=FStar.Bijection.fst(29,5-29,12); use=FStar.Bijection.fst(29,5-29,12)
                     (= (Prims.op_LessThan @x0 @x1) (BoxBool true))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fst(28,2-30,4)
                     (and
                      ;; def=FStar.Functions.fsti(58,28-58,35); use=FStar.Bijection.fst(29,28-29,30)
                      (or
                       label_3
                       ;; def=FStar.Functions.fsti(58,28-58,35); use=FStar.Bijection.fst(29,28-29,30)
                       (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(28,2-30,4)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Prims.nat)
                          ;; def=FStar.Functions.fsti(58,21-58,23); use=FStar.Bijection.fst(28,2-30,4)
                          (= @x0 @x7))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(28,2-30,4)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.unit)
                             ;; def=FStar.Functions.fsti(59,10-59,24); use=FStar.Bijection.fst(28,2-30,4)
                             (not
                              ;; def=FStar.Functions.fsti(59,13-59,23); use=FStar.Bijection.fst(28,2-30,4)
                              (Valid
                               ;; def=FStar.Functions.fsti(59,13-59,23); use=FStar.Bijection.fst(28,2-30,4)
                               (FStar.Functions.is_inj
                                U_zero
                                U_zero
                                (FStar.Fin.fin @x1)
                                (FStar.Fin.fin @x0)
                                (FStar.Bijection.__proj__Mkbijection__item__left
                                 U_zero
                                 U_zero
                                 (FStar.Fin.fin @x0)
                                 (FStar.Fin.fin @x1)
                                 @x2)))))
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(28,2-30,4)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(28,2-30,4)
                             (ApplyTT @x6 @x8)))
                           :qid @query.9)))
                        :qid @query.8))))
                    (implies
                     ;; def=Prims.fst(355,19-355,21); use=FStar.Bijection.fst(28,2-30,4)
                     (not
                      ;; def=FStar.Bijection.fst(29,5-29,12); use=FStar.Bijection.fst(29,5-29,12)
                      (= (Prims.op_LessThan @x0 @x1) (BoxBool true)))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fst(28,2-30,4)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.bool)
                         ;; def=FStar.Bijection.fst(29,2-29,39); use=FStar.Bijection.fst(29,2-29,39)
                         (= (Prims.op_LessThan @x0 @x1) @x7))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(28,2-30,4)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType @x8 Prims.unit)
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(28,2-30,4)
                           (Valid
                            ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(28,2-30,4)
                            (ApplyTT @x6 @x8)))
                          :qid @query.11)))
                       :qid @query.10)))))
                  :qid @query.5))
                ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fst(28,2-30,4)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fst(28,2-30,4)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Bijection.fst(28,2-30,4)
            (and
             (implies
              ;; def=FStar.Bijection.fst(28,5-28,12); use=FStar.Bijection.fst(28,5-28,12)
              (= (Prims.op_GreaterThan @x0 @x1) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fst(28,2-30,4)
              (and
               ;; def=FStar.Functions.fsti(58,28-58,35); use=FStar.Bijection.fst(28,28-28,30)
               (or
                label_4
                ;; def=FStar.Functions.fsti(58,28-58,35); use=FStar.Bijection.fst(28,28-28,30)
                (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x0)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(28,2-30,4)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.nat)
                   ;; def=FStar.Functions.fsti(58,21-58,23); use=FStar.Bijection.fst(28,2-30,4)
                   (= @x1 @x5))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(28,2-30,4)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=FStar.Functions.fsti(59,10-59,24); use=FStar.Bijection.fst(28,2-30,4)
                      (not
                       ;; def=FStar.Functions.fsti(59,13-59,23); use=FStar.Bijection.fst(28,2-30,4)
                       (Valid
                        ;; def=FStar.Functions.fsti(59,13-59,23); use=FStar.Bijection.fst(28,2-30,4)
                        (FStar.Functions.is_inj
                         U_zero
                         U_zero
                         (FStar.Fin.fin @x0)
                         (FStar.Fin.fin @x1)
                         (FStar.Bijection.__proj__Mkbijection__item__right
                          U_zero
                          U_zero
                          (FStar.Fin.fin @x0)
                          (FStar.Fin.fin @x1)
                          @x2)))))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(28,2-30,4)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(28,2-30,4)
                      (ApplyTT @x4 @x6)))
                    :qid @query.13)))
                 :qid @query.12))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Bijection.fst(28,2-30,4)
              (not
               ;; def=FStar.Bijection.fst(28,5-28,12); use=FStar.Bijection.fst(28,5-28,12)
               (= (Prims.op_GreaterThan @x0 @x1) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fst(28,2-30,4)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.Bijection.fst(28,2-28,40); use=FStar.Bijection.fst(28,2-28,40)
                  (= (Prims.op_GreaterThan @x0 @x1) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fst(28,2-30,4)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(28,2-30,4)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Bijection.fst(28,2-30,4)
                     (ApplyTT @x4 @x6)))
                   :qid @query.15)))
                :qid @query.14)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.__bij_cardinal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (exists (b: FStar.Fin.fin n1 =~ FStar.Fin.fin n2). Prims.l_True) /\
;     (forall (pure_result: Prims.unit). n1 == n2 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: FStar.Fin.fin n1 =~ FStar.Fin.fin n2). n1 == n2) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_cardinal’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Bijection.fst(33,20-33,55); use=FStar.Bijection.fst(35,4-35,49)
          (exists ((@x3 Term))
           (! (HasType
             @x3
             (FStar.Bijection.op_Equals_Tilde U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(35,4-35,49)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Bijection.fst(34,19-34,27); use=FStar.Bijection.fst(35,4-35,49)
              (or
               label_2
               ;; def=FStar.Bijection.fst(34,19-34,27); use=FStar.Bijection.fst(35,4-35,49)
               (= @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(35,4-35,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(35,4-35,49)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(35,4-35,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(35,4-35,49)
               (ApplyTT @x2 @x3)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fst(35,4-35,49)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Bijection.fst(35,14-35,26)
             (forall ((@x4 Term))
              (! (implies
                (HasType
                 @x4
                 (FStar.Bijection.op_Equals_Tilde
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)))
                ;; def=FStar.Bijection.fsti(161,10-161,20); use=FStar.Bijection.fst(35,14-35,26)
                (= @x0 @x1))
               :qid @query.5)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(35,4-35,49)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fst(35,4-35,49)
             (ApplyTT @x2 @x3)))
           :qid @query.4)))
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

; QUERY ID: (FStar.Bijection.bij_cardinal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
; _: either (fin n1) (fin n2) -> Prims.GTot (fin (n1 + n2))
(declare-fun Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 (Term Term) Term)
; kinding_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(170,20-173,40); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770))
  :named kinding_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(170,20-173,40); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 @x2 @x3)))
    :qid FStar.Bijection_pre_typing_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770))
  :named FStar.Bijection_pre_typing_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770))
; interpretation_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(170,20-173,40); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 @x1 @x2))
     ;; def=FStar.Bijection.fsti(170,20-173,40); use=FStar.Bijection.fsti(170,2-179,29)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x1) (FStar.Fin.fin @x2)))
        (HasType (ApplyTT @x0 @x3) (FStar.Fin.fin (Prims.op_Addition @x1 @x2))))
       :pattern ((ApplyTT @x0 @x3))
       :qid FStar.Bijection_interpretation_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 @x1 @x2)))
    :qid FStar.Bijection_interpretation_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770))
  :named FStar.Bijection_interpretation_Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770))
; _: fin (n1 + n2) -> Prims.GTot (either (fin n1) (fin n2))
(declare-fun Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e (Term Term) Term)
; kinding_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(170,20-173,40); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e))
  :named kinding_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(170,20-173,40); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e @x2 @x3)))
    :qid FStar.Bijection_pre_typing_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e))
  :named FStar.Bijection_pre_typing_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e))
; interpretation_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(170,20-173,40); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e @x1 @x2))
     ;; def=FStar.Bijection.fsti(170,20-173,40); use=FStar.Bijection.fsti(170,2-179,29)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (FStar.Fin.fin (Prims.op_Addition @x1 @x2)))
        (HasType
         (ApplyTT @x0 @x3)
         (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x1) (FStar.Fin.fin @x2))))
       :pattern ((ApplyTT @x0 @x3))
       :qid FStar.Bijection_interpretation_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e @x1 @x2)))
    :qid FStar.Bijection_interpretation_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e))
  :named FStar.Bijection_interpretation_Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e))
(declare-fun Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62))
  :named refinement_kinding_Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(170,2-179,29)
      (=
       (let
         ((@lb5
           (Prims.op_LessThan
            (let ((@lb5 @x4))
             (ite
              (is-FStar.Pervasives.Inl @lb5)
              (FStar.Pervasives.Inl_@v @lb5)
              (ite
               (is-FStar.Pervasives.Inr @lb5)
               (Prims.op_Addition @x2 (FStar.Pervasives.Inr_@v @lb5))
               Tm_unit)))
            @x2)))
        (ite
         (= @lb5 (BoxBool true))
         (FStar.Pervasives.Inl
          U_zero
          U_zero
          (FStar.Fin.fin @x2)
          (FStar.Fin.fin @x3)
          (let ((@lb6 @x4))
           (ite
            (is-FStar.Pervasives.Inl @lb6)
            (FStar.Pervasives.Inl_@v @lb6)
            (ite
             (is-FStar.Pervasives.Inr @lb6)
             (Prims.op_Addition @x2 (FStar.Pervasives.Inr_@v @lb6))
             Tm_unit))))
         (FStar.Pervasives.Inr
          U_zero
          U_zero
          (FStar.Fin.fin @x2)
          (FStar.Fin.fin @x3)
          (Prims.op_Subtraction
           (let ((@lb6 @x4))
            (ite
             (is-FStar.Pervasives.Inl @lb6)
             (FStar.Pervasives.Inl_@v @lb6)
             (ite
              (is-FStar.Pervasives.Inr @lb6)
              (Prims.op_Addition @x2 (FStar.Pervasives.Inr_@v @lb6))
              Tm_unit)))
           @x2))))
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62))
  :named refinement_interpretation_Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62))
; haseq for Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62 @x0 @x1 @x2))))
    :qid haseqTm_refine_661ab34cfd81f115c07a9c8f8c18fe62))
  :named haseqTm_refine_661ab34cfd81f115c07a9c8f8c18fe62))
; x: either (fin n1) (fin n2)   -> squash ((match             (match x with               | FStar.Pervasives.Inl i -> i               | FStar.Pervasives.Inr j -> n1 + j) <             n1           with           | true ->             Inl             (match x with               | FStar.Pervasives.Inl i -> i               | FStar.Pervasives.Inr j -> n1 + j)           | _ ->             Inr             ((match x with                 | FStar.Pervasives.Inl i -> i                 | FStar.Pervasives.Inr j -> n1 + j) -               n1)) ==         x)
(declare-fun Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881 (Term Term) Term)
; kinding_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-170,44); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881))
  :named kinding_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-170,44); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881 @x2 @x3)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881))
  :named FStar.Bijection_pre_typing_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881))
; interpretation_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-170,44); use=FStar.Bijection.fsti(170,2-179,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881 @x1 @x2))
     (and
      ;; def=FStar.Bijection.fsti(25,22-170,44); use=FStar.Bijection.fsti(170,2-179,29)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x1) (FStar.Fin.fin @x2)))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_661ab34cfd81f115c07a9c8f8c18fe62 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881 @x1 @x2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881))
  :named FStar.Bijection_interpretation_Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881))

(declare-fun Tm_abs_ebf651f973cab6bbdaacea1963bd6db7 (Term Term) Term)
; typing_Tm_abs_ebf651f973cab6bbdaacea1963bd6db7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(175,4-177,21); use=FStar.Bijection.fsti(175,4-177,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_ebf651f973cab6bbdaacea1963bd6db7 @x0 @x1)
     (Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e @x0 @x1))
    :pattern ((Tm_abs_ebf651f973cab6bbdaacea1963bd6db7 @x0 @x1))
    :qid typing_Tm_abs_ebf651f973cab6bbdaacea1963bd6db7))
  :named typing_Tm_abs_ebf651f973cab6bbdaacea1963bd6db7))
; interpretation_Tm_abs_ebf651f973cab6bbdaacea1963bd6db7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(175,4-177,21); use=FStar.Bijection.fsti(175,4-177,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_ebf651f973cab6bbdaacea1963bd6db7 @x1 @x2) @x0)
     (let ((@lb3 (Prims.op_LessThan @x0 @x1)))
      (ite
       (= @lb3 (BoxBool true))
       (FStar.Pervasives.Inl U_zero U_zero (FStar.Fin.fin @x1) (FStar.Fin.fin @x2) @x0)
       (FStar.Pervasives.Inr
        U_zero
        U_zero
        (FStar.Fin.fin @x1)
        (FStar.Fin.fin @x2)
        (Prims.op_Subtraction @x0 @x1)))))
    :pattern ((ApplyTT (Tm_abs_ebf651f973cab6bbdaacea1963bd6db7 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_ebf651f973cab6bbdaacea1963bd6db7))
  :named interpretation_Tm_abs_ebf651f973cab6bbdaacea1963bd6db7))

(declare-fun Tm_abs_209d3878a3a38070d353d8acd595d166 (Term Term) Term)
; typing_Tm_abs_209d3878a3a38070d353d8acd595d166
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(171,4-173,23); use=FStar.Bijection.fsti(171,4-173,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_209d3878a3a38070d353d8acd595d166 @x0 @x1)
     (Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 @x0 @x1))
    :pattern ((Tm_abs_209d3878a3a38070d353d8acd595d166 @x0 @x1))
    :qid typing_Tm_abs_209d3878a3a38070d353d8acd595d166))
  :named typing_Tm_abs_209d3878a3a38070d353d8acd595d166))
; interpretation_Tm_abs_209d3878a3a38070d353d8acd595d166
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(171,4-173,23); use=FStar.Bijection.fsti(171,4-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_209d3878a3a38070d353d8acd595d166 @x1 @x2) @x0)
     (let ((@lb3 @x0))
      (ite
       (is-FStar.Pervasives.Inl @lb3)
       (FStar.Pervasives.Inl_@v @lb3)
       (ite
        (is-FStar.Pervasives.Inr @lb3)
        (Prims.op_Addition @x1 (FStar.Pervasives.Inr_@v @lb3))
        Tm_unit))))
    :pattern ((ApplyTT (Tm_abs_209d3878a3a38070d353d8acd595d166 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_209d3878a3a38070d353d8acd595d166))
  :named interpretation_Tm_abs_209d3878a3a38070d353d8acd595d166))
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat).
;   (* - Could not prove post-condition *)
;   (forall (x: FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2)).
;       (* - Could not prove post-condition *)
;       forall (k: Prims.pure_post (FStar.Fin.fin (n1 + n2))).
;         (forall (x: FStar.Fin.fin (n1 + n2)). {:pattern Prims.guard_free (k x)} k x) ==>
;         (~(Inl? x) /\ ~(Inr? x) ==> Prims.l_False) /\
;         (forall (b: FStar.Fin.fin n1).
;             x == FStar.Pervasives.Inl b ==> 0 <= b /\ b < n1 ==> 0 <= b /\ b < n1 + n2) /\
;         (~(Inl? x) ==>
;           (forall (b: FStar.Fin.fin n2).
;               x == FStar.Pervasives.Inr b ==> 0 <= n1 + b /\ n1 + b < n1 + n2))) /\
;   (forall (any_result:
;       (_: FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2)
;           -> Prims.GTot (FStar.Fin.fin (n1 + n2)))).
;       (fun x ->
;           (match x with
;             | FStar.Pervasives.Inl i -> i
;             | FStar.Pervasives.Inr j -> n1 + j)
;           <:
;           FStar.Fin.fin (n1 + n2)) ==
;       any_result ==>
;       (forall (i: FStar.Fin.fin (n1 + n2)).
;           (* - Could not prove post-condition *)
;           forall (k:
;             Prims.pure_post (FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2))).
;             (forall (x: FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2)).
;                 {:pattern Prims.guard_free (k x)}
;                 k x) ==>
;             (i < n1 == true ==> 0 <= i /\ i < n1 + n2 ==> 0 <= i /\ i < n1) /\
;             (~(i < n1 = true) ==>
;               (forall (b: Prims.bool). i < n1 == b ==> 0 <= i - n1 /\ i - n1 < n2))) /\
;       (forall (any_result:
;           (_: FStar.Fin.fin (n1 + n2)
;               -> Prims.GTot (FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2)))).
;           (fun i ->
;               (match i < n1 with
;                 | true -> FStar.Pervasives.Inl i
;                 | _ -> FStar.Pervasives.Inr (i - n1))
;               <:
;               FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2)) ==
;           any_result ==>
;           (forall (_: FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2)).
;               (* - Could not prove post-condition *)
;               (match
;                   (match _ with
;                     | FStar.Pervasives.Inl i -> i
;                     | FStar.Pervasives.Inr j -> n1 + j) <
;                   n1
;                 with
;                 | true ->
;                   FStar.Pervasives.Inl
;                   (match _ with
;                     | FStar.Pervasives.Inl i -> i
;                     | FStar.Pervasives.Inr j -> n1 + j)
;                 | _ ->
;                   FStar.Pervasives.Inr
;                   ((match _ with
;                       | FStar.Pervasives.Inl i -> i
;                       | FStar.Pervasives.Inr j -> n1 + j) -
;                     n1)) ==
;               _) /\
;           (forall (any_result:
;               (x: FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2)
;                   -> Prims.squash ((match
;                             (match x with
;                               | FStar.Pervasives.Inl i -> i
;                               | FStar.Pervasives.Inr j -> n1 + j) <
;                             n1
;                           with
;                           | true ->
;                             FStar.Pervasives.Inl
;                             (match x with
;                               | FStar.Pervasives.Inl i -> i
;                               | FStar.Pervasives.Inr j -> n1 + j)
;                           | _ ->
;                             FStar.Pervasives.Inr
;                             ((match x with
;                                 | FStar.Pervasives.Inl i -> i
;                                 | FStar.Pervasives.Inr j -> n1 + j) -
;                               n1)) ==
;                         x)))
;               (_: FStar.Fin.fin (n1 + n2)).
;               (* - Could not prove post-condition *)
;               (match
;                   match _ < n1 with
;                   | true -> FStar.Pervasives.Inl _
;                   | _ -> FStar.Pervasives.Inr (_ - n1)
;                 with
;                 | FStar.Pervasives.Inl i -> i
;                 | FStar.Pervasives.Inr j -> n1 + j) ==
;               _)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_nat_sum’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(170,2-179,29)
      (and
       ;; def=FStar.Bijection.fsti(170,2-179,29); use=FStar.Bijection.fsti(170,2-179,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType
           @x2
           (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
          ;; def=FStar.Bijection.fsti(170,2-179,29); use=FStar.Bijection.fsti(170,2-179,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Prims.pure_post U_zero (FStar.Fin.fin (Prims.op_Addition @x0 @x1))))
              ;; def=Prims.fst(368,29-368,90); use=FStar.Bijection.fsti(171,4-173,23)
              (forall ((@x4 Term))
               (! ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(171,4-173,23)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(171,4-173,23)
                 (ApplyTT @x3 @x4))
                :pattern ((ApplyTT @x3 @x4))
                :qid @query.3)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(171,4-173,23)
             (and
              (implies
               ;; def=FStar.Bijection.fsti(170,16-170,17); use=FStar.Bijection.fsti(171,11-171,12)
               (and
                ;; def=FStar.Bijection.fsti(170,16-170,17); use=FStar.Bijection.fsti(171,11-171,12)
                (not
                 ;; def=FStar.Bijection.fsti(170,16-170,17); use=FStar.Bijection.fsti(171,11-171,12)
                 (BoxBool_proj_0
                  (FStar.Pervasives.uu___is_Inl
                   U_zero
                   U_zero
                   (FStar.Fin.fin @x0)
                   (FStar.Fin.fin @x1)
                   @x2)))
                ;; def=FStar.Bijection.fsti(170,16-170,17); use=FStar.Bijection.fsti(171,11-171,12)
                (not
                 ;; def=FStar.Bijection.fsti(170,16-170,17); use=FStar.Bijection.fsti(171,11-171,12)
                 (BoxBool_proj_0
                  (FStar.Pervasives.uu___is_Inr
                   U_zero
                   U_zero
                   (FStar.Fin.fin @x0)
                   (FStar.Fin.fin @x1)
                   @x2))))
               label_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(171,4-173,23)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (FStar.Fin.fin @x0))
                  ;; def=FStar.Bijection.fsti(170,16-172,12); use=FStar.Bijection.fsti(171,11-172,12)
                  (=
                   @x2
                   (FStar.Pervasives.Inl U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1) @x4))
                  ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(172,16-172,17)
                  (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x4))
                  ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(172,16-172,17)
                  (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x0)))
                 ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Bijection.fsti(172,16-172,17)
                 (and
                  ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(172,16-172,17)
                  (or
                   label_2
                   ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(172,16-172,17)
                   (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x4)))
                  ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(172,16-172,17)
                  (or
                   label_3
                   ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(172,16-172,17)
                   (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (Prims.op_Addition @x0 @x1))))))
                :qid @query.4))
              (implies
               ;; def=Prims.fst(355,19-355,21); use=FStar.Bijection.fsti(171,4-173,23)
               (not
                ;; def=FStar.Bijection.fsti(170,16-170,17); use=FStar.Bijection.fsti(171,11-171,12)
                (BoxBool_proj_0
                 (FStar.Pervasives.uu___is_Inl
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  @x2)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(171,4-173,23)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.Fin.fin @x1))
                   ;; def=FStar.Bijection.fsti(170,16-173,12); use=FStar.Bijection.fsti(171,11-173,12)
                   (=
                    @x2
                    (FStar.Pervasives.Inr U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1) @x4)))
                  ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Bijection.fsti(173,16-173,22)
                  (and
                   ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(173,16-173,22)
                   (or
                    label_4
                    ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(173,16-173,22)
                    (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (Prims.op_Addition @x0 @x4))))
                   ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(173,16-173,22)
                   (or
                    label_5
                    ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(173,16-173,22)
                    (<
                     (BoxInt_proj_0 (Prims.op_Addition @x0 @x4))
                     (BoxInt_proj_0 (Prims.op_Addition @x0 @x1))))))
                 :qid @query.5)))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(170,2-179,29)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_ghost_arrow_1a450dd3a71b80d02164bcc82f681770 @x0 @x1))
           ;; def=FStar.Bijection.fsti(19,2-173,23); use=FStar.Bijection.fsti(170,2-179,29)
           (= (Tm_abs_209d3878a3a38070d353d8acd595d166 @x0 @x1) @x2))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(170,2-179,29)
          (and
           ;; def=FStar.Bijection.fsti(170,2-179,29); use=FStar.Bijection.fsti(170,2-179,29)
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 (FStar.Fin.fin (Prims.op_Addition @x0 @x1)))
              ;; def=FStar.Bijection.fsti(170,2-179,29); use=FStar.Bijection.fsti(170,2-179,29)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType
                   @x4
                   (Prims.pure_post
                    U_zero
                    (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1))))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.Bijection.fsti(175,4-177,21)
                  (forall ((@x5 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(175,4-177,21)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(175,4-177,21)
                     (ApplyTT @x4 @x5))
                    :pattern ((ApplyTT @x4 @x5))
                    :qid @query.9)))
                 ;; def=Prims.fst(355,2-355,39); use=FStar.Bijection.fsti(175,4-177,21)
                 (and
                  (implies
                   (and
                    ;; def=FStar.Bijection.fsti(175,7-175,13); use=FStar.Bijection.fsti(175,7-175,13)
                    (= (Prims.op_LessThan @x3 @x0) (BoxBool true))
                    ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(176,13-176,14)
                    (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
                    ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(176,13-176,14)
                    (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (Prims.op_Addition @x0 @x1))))
                   ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Bijection.fsti(176,13-176,14)
                   (and
                    ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(176,13-176,14)
                    (or
                     label_6
                     ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(176,13-176,14)
                     (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3)))
                    ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(176,13-176,14)
                    (or
                     label_7
                     ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(176,13-176,14)
                     (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0)))))
                  (implies
                   ;; def=Prims.fst(355,19-355,21); use=FStar.Bijection.fsti(175,4-177,21)
                   (not
                    ;; def=FStar.Bijection.fsti(175,7-175,13); use=FStar.Bijection.fsti(175,7-175,13)
                    (= (Prims.op_LessThan @x3 @x0) (BoxBool true)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.Bijection.fsti(175,4-177,21)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.bool)
                       ;; def=FStar.Bijection.fsti(175,7-177,21); use=FStar.Bijection.fsti(175,7-177,21)
                       (= (Prims.op_LessThan @x3 @x0) @x5))
                      ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Bijection.fsti(177,13-177,21)
                      (and
                       ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(177,13-177,21)
                       (or
                        label_8
                        ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Bijection.fsti(177,13-177,21)
                        (<=
                         (BoxInt_proj_0 (BoxInt 0))
                         (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x0))))
                       ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(177,13-177,21)
                       (or
                        label_9
                        ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Bijection.fsti(177,13-177,21)
                        (< (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x0)) (BoxInt_proj_0 @x1)))))
                     :qid @query.10)))))
                :qid @query.8)))
             :qid @query.7))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(170,2-179,29)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (Tm_ghost_arrow_782c1f02a1ced2fd9e9714543f57ff1e @x0 @x1))
               ;; def=FStar.Bijection.fsti(20,2-177,21); use=FStar.Bijection.fsti(170,2-179,29)
               (= (Tm_abs_ebf651f973cab6bbdaacea1963bd6db7 @x0 @x1) @x3))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(170,2-179,29)
              (and
               ;; def=FStar.Bijection.fsti(170,2-179,29); use=FStar.Bijection.fsti(170,2-179,29)
               (forall ((@x4 Term))
                (! (implies
                  (HasType
                   @x4
                   (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
                  ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(179,25-179,27)
                  (or
                   label_10
                   ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(179,25-179,27)
                   (=
                    (let
                      ((@lb5
                        (Prims.op_LessThan
                         (let ((@lb5 @x4))
                          (ite
                           (is-FStar.Pervasives.Inl @lb5)
                           (FStar.Pervasives.Inl_@v @lb5)
                           (ite
                            (is-FStar.Pervasives.Inr @lb5)
                            (Prims.op_Addition @x0 (FStar.Pervasives.Inr_@v @lb5))
                            Tm_unit)))
                         @x0)))
                     (ite
                      (= @lb5 (BoxBool true))
                      (FStar.Pervasives.Inl
                       U_zero
                       U_zero
                       (FStar.Fin.fin @x0)
                       (FStar.Fin.fin @x1)
                       (let ((@lb6 @x4))
                        (ite
                         (is-FStar.Pervasives.Inl @lb6)
                         (FStar.Pervasives.Inl_@v @lb6)
                         (ite
                          (is-FStar.Pervasives.Inr @lb6)
                          (Prims.op_Addition @x0 (FStar.Pervasives.Inr_@v @lb6))
                          Tm_unit))))
                      (FStar.Pervasives.Inr
                       U_zero
                       U_zero
                       (FStar.Fin.fin @x0)
                       (FStar.Fin.fin @x1)
                       (Prims.op_Subtraction
                        (let ((@lb6 @x4))
                         (ite
                          (is-FStar.Pervasives.Inl @lb6)
                          (FStar.Pervasives.Inl_@v @lb6)
                          (ite
                           (is-FStar.Pervasives.Inr @lb6)
                           (Prims.op_Addition @x0 (FStar.Pervasives.Inr_@v @lb6))
                           Tm_unit)))
                        @x0))))
                    @x4)))
                 :qid @query.12))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(170,2-179,29)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 (Tm_arrow_e5e280e8a712c79e19d79ce4a3d4d881 @x0 @x1))
                  ;; def=FStar.Bijection.fsti(170,2-179,29); use=FStar.Bijection.fsti(170,2-179,29)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 (FStar.Fin.fin (Prims.op_Addition @x0 @x1)))
                     ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(178,25-178,27)
                     (or
                      label_11
                      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(178,25-178,27)
                      (=
                       (let
                         ((@lb6
                           (let ((@lb6 (Prims.op_LessThan @x5 @x0)))
                            (ite
                             (= @lb6 (BoxBool true))
                             (FStar.Pervasives.Inl
                              U_zero
                              U_zero
                              (FStar.Fin.fin @x0)
                              (FStar.Fin.fin @x1)
                              @x5)
                             (FStar.Pervasives.Inr
                              U_zero
                              U_zero
                              (FStar.Fin.fin @x0)
                              (FStar.Fin.fin @x1)
                              (Prims.op_Subtraction @x5 @x0))))))
                        (ite
                         (is-FStar.Pervasives.Inl @lb6)
                         (FStar.Pervasives.Inl_@v @lb6)
                         (ite
                          (is-FStar.Pervasives.Inr @lb6)
                          (Prims.op_Addition @x0 (FStar.Pervasives.Inr_@v @lb6))
                          Tm_unit)))
                       @x5)))
                    :qid @query.14)))
                 :qid @query.13))))
             :qid @query.11))))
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

; QUERY ID: (FStar.Bijection.bij_nat_sum, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: 'a -> 'b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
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
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.Ghost.tot_to_gtot; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(69,21-69,33); use=FStar.Ghost.fsti(69,21-69,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.Ghost.fsti(69,21-69,33); use=FStar.Ghost.fsti(69,21-69,33)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Ghost_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.Ghost_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.Ghost_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.Ghost.tot_to_gtot; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(69,21-69,33); use=FStar.Ghost.fsti(69,21-69,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
(push) ;; push{1
; universe local constant
(declare-fun uu___158 () Universe)
; universe local constant
(declare-fun uu___159 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







(declare-fun Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a (Term Term Universe Universe Term) Term)
; typing_Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(198,22-198,29); use=FStar.Bijection.fsti(203,11-203,16)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a @x0 @x1 @u2 @u3 @x4)
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a @x0 @x1 @u2 @u3 @x4))
    :qid typing_Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a))
  :named typing_Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a))
; interpretation_Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(198,22-198,29); use=FStar.Bijection.fsti(203,11-203,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a @x1 @x2 @u3 @u4 @x5) @x0)
     (ApplyTT @x5 @x0))
    :pattern ((ApplyTT (Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a @x1 @x2 @u3 @u4 @x5) @x0))
    :qid interpretation_Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a))
  :named interpretation_Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a))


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
    :qid @kick_partial_app_f0bfa62d83518a5be776439ba73652f9))
  :named @kick_partial_app_f0bfa62d83518a5be776439ba73652f9))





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
    :qid @kick_partial_app_2b322d467a322968f55371d66902d202))
  :named @kick_partial_app_2b322d467a322968f55371d66902d202))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (right: (_: a -> b))
;   (left: (_: b -> a))
;   (right_left: (x: b -> Prims.squash (right (left x) == x)))
;   (left_right: (x: a -> Prims.squash (left (right x) == x))).
;   (* - Could not prove post-condition *)
;   (forall (x: a).
;       right x ==
;       (FStar.Bijection.Mkbijection (fun x -> right x) (fun x -> left x) left_right right_left).right
;         x) /\
;   (forall (any_result: (_: a -> b)).
;       right == any_result ==>
;       (forall (x: b).
;           left x ==
;           (FStar.Bijection.Mkbijection (fun x -> right x) (fun x -> left x) left_right right_left)
;             .left x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_cbij’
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
       (HasType @x0 (Tm_type uu___158))
       (HasType @x1 (Tm_type uu___159))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___158 uu___159))
       (HasType @x3 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x0 uu___159 uu___158))
       (HasType @x4 (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x1 uu___159 @x2 @x3))
       (HasType @x5 (Tm_arrow_c2aa84fb1808b6cf77429a98bf2ed777 @x0 uu___158 @x3 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(197,2-204,15)
      (and
       ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(203,11-203,16)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 @x0)
          ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(203,11-203,16)
          (or
           label_1
           ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(203,11-203,16)
           (=
            (ApplyTT @x2 @x6)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___158 uu___159) @x0)
               @x1)
              (FStar.Bijection.Mkbijection
               uu___158
               uu___159
               @x0
               @x1
               (Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a @x0 @x1 uu___158 uu___159 @x2)
               (Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a @x1 @x0 uu___159 uu___158 @x3)
               @x5
               @x4))
             @x6))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(197,2-204,15)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___158 uu___159))
           ;; def=FStar.Bijection.fsti(186,2-192,8); use=FStar.Bijection.fsti(197,2-204,15)
           (= @x2 @x6))
          ;; def=FStar.Bijection.fsti(187,27-187,58); use=FStar.Bijection.fsti(204,10-204,14)
          (forall ((@x7 Term))
           (! (implies
             (HasType @x7 @x1)
             ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(204,10-204,14)
             (or
              label_2
              ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(204,10-204,14)
              (=
               (ApplyTT @x3 @x7)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___158 uu___159)
                   @x0)
                  @x1)
                 (FStar.Bijection.Mkbijection
                  uu___158
                  uu___159
                  @x0
                  @x1
                  (Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a @x0 @x1 uu___158 uu___159 @x2)
                  (Tm_abs_4005281a3ed4a6262fc61ac890f6ca7a @x1 @x0 uu___159 uu___158 @x3)
                  @x5
                  @x4))
                @x7))))
            :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.mk_cbij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Bijection.bij_self (Universe Term) Term)
(declare-fun FStar.Pervasives.id (Universe Term Term) Term)
(declare-fun FStar.Pervasives.id@tok (Universe) Term)
(declare-fun Tm_abs_02546a65dbe76eb32e48ce8f2f760bad (Term Universe) Term)
(declare-fun Tm_abs_7c92667df112648c3153c5889692dc2e (Term Universe) Term)
; _: a -> squash (id (id _) == _)
(declare-fun Tm_arrow_10e83661e8dcbe4565dae10bba8668c1 (Term Universe) Term)
; x: a -> a
(declare-fun Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 (Term Universe) Term)
; x: a -> a
(declare-fun Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c (Universe) Term)
(declare-fun Tm_refine_412f20dc479ca571b57da0cafa619e62 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.id @u0 @x1 @x2) (ApplyTT (ApplyTT (FStar.Pervasives.id@tok @u0) @x1) @x2))
    :pattern ((FStar.Pervasives.id @u0 @x1 @x2))
    :qid @kick_partial_app_8448f5ce8ec558d530c3a05139ab453e))
  :named @kick_partial_app_8448f5ce8ec558d530c3a05139ab453e))
; interpretation_Tm_arrow_10e83661e8dcbe4565dae10bba8668c1
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-58,15); use=FStar.Bijection.fsti(58,25-63,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_10e83661e8dcbe4565dae10bba8668c1 @x1 @u2))
     (and
      ;; def=FStar.Bijection.fsti(25,22-58,15); use=FStar.Bijection.fsti(58,25-63,29)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_refine_412f20dc479ca571b57da0cafa619e62 @u2 @x1 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_10e83661e8dcbe4565dae10bba8668c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_10e83661e8dcbe4565dae10bba8668c1 @x1 @u2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_10e83661e8dcbe4565dae10bba8668c1))
  :named FStar.Bijection_interpretation_Tm_arrow_10e83661e8dcbe4565dae10bba8668c1))
; interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49
;;; Fact-ids: Name FStar.Injection.cinj_id; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(110,13-110,14); use=FStar.Injection.fsti(110,18-110,19)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x1 @u2))
     (and
      ;; def=FStar.Injection.fsti(110,13-110,14); use=FStar.Injection.fsti(110,18-110,19)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x1))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Injection_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x1 @u2)))
    :qid FStar.Injection_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
  :named FStar.Injection_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
; interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,9-130,16); use=FStar.Pervasives.fsti(130,12-130,28)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u1))
     (and
      ;; def=FStar.Pervasives.fsti(130,9-130,16); use=FStar.Pervasives.fsti(130,12-130,28)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Pervasives_interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(130,9-130,16); use=FStar.Pervasives.fsti(130,12-130,28)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Pervasives_interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u1)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c))
  :named FStar.Pervasives_interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c))
; Equation for FStar.Bijection.bij_self
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(58,4-58,12); use=FStar.Bijection.fsti(58,4-58,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Bijection.bij_self @u0 @x1)
     (FStar.Bijection.Mkbijection
      @u0
      @u0
      @x1
      @x1
      (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u0)
      (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u0)
      (Tm_abs_7c92667df112648c3153c5889692dc2e @x1 @u0)
      (Tm_abs_7c92667df112648c3153c5889692dc2e @x1 @u0)))
    :pattern ((FStar.Bijection.bij_self @u0 @x1))
    :qid equation_FStar.Bijection.bij_self))
  :named equation_FStar.Bijection.bij_self))
; Equation for FStar.Pervasives.id
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.id @u0 @x1 @x2) @x2)
    :pattern ((FStar.Pervasives.id @u0 @x1 @x2))
    :qid equation_FStar.Pervasives.id))
  :named equation_FStar.Pervasives.id))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Pervasives.id@tok @u0) (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u0))
    :pattern ((FStar.Pervasives.id@tok @u0))
    :qid function_token_typing_FStar.Pervasives.id))
  :named function_token_typing_FStar.Pervasives.id))
; haseq for Tm_refine_412f20dc479ca571b57da0cafa619e62
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(60,2-63,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_412f20dc479ca571b57da0cafa619e62 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_412f20dc479ca571b57da0cafa619e62 @u0 @x1 @x2))))
    :qid haseqTm_refine_412f20dc479ca571b57da0cafa619e62))
  :named haseqTm_refine_412f20dc479ca571b57da0cafa619e62))
; interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad
;;; Fact-ids: Name FStar.Injection.cinj_id; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Pervasives.fsti(130,31-130,32); use=FStar.Injection.fsti(110,38-110,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u2) @x0) @x0)
    :pattern ((ApplyTT (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u2) @x0))
    :qid interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
  :named interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
; interpretation_Tm_abs_7c92667df112648c3153c5889692dc2e
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(63,25-63,27); use=FStar.Bijection.fsti(63,25-63,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_7c92667df112648c3153c5889692dc2e @x1 @u2) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_7c92667df112648c3153c5889692dc2e @x1 @u2) @x0))
    :qid interpretation_Tm_abs_7c92667df112648c3153c5889692dc2e))
  :named interpretation_Tm_abs_7c92667df112648c3153c5889692dc2e))
; kinding_Tm_arrow_10e83661e8dcbe4565dae10bba8668c1
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-58,15); use=FStar.Bijection.fsti(58,25-63,29)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_10e83661e8dcbe4565dae10bba8668c1 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_10e83661e8dcbe4565dae10bba8668c1 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_10e83661e8dcbe4565dae10bba8668c1))
  :named kinding_Tm_arrow_10e83661e8dcbe4565dae10bba8668c1))
; kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49
;;; Fact-ids: Name FStar.Injection.cinj_id; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(110,13-110,14); use=FStar.Injection.fsti(110,18-110,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
  :named kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
; kinding_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,9-130,16); use=FStar.Pervasives.fsti(130,12-130,28)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c))
  :named kinding_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(60,2-63,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_412f20dc479ca571b57da0cafa619e62 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(60,2-63,29)
      (=
       (ApplyTT
        (ApplyTT (FStar.Pervasives.id@tok @u2) @x3)
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok @u2) @x3) @x4))
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_412f20dc479ca571b57da0cafa619e62 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_412f20dc479ca571b57da0cafa619e62))
  :named refinement_interpretation_Tm_refine_412f20dc479ca571b57da0cafa619e62))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(60,2-63,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_412f20dc479ca571b57da0cafa619e62 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_412f20dc479ca571b57da0cafa619e62 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_412f20dc479ca571b57da0cafa619e62))
  :named refinement_kinding_Tm_refine_412f20dc479ca571b57da0cafa619e62))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Pervasives.id@tok @u0) @x1) @x2)
       (FStar.Pervasives.id @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.id@tok @u0) @x1) @x2))
      :pattern ((FStar.Pervasives.id @u0 @x1 @x2))
      :qid token_correspondence_FStar.Pervasives.id.1))
    :pattern ((FStar.Pervasives.id@tok @u0))
    :qid token_correspondence_FStar.Pervasives.id))
  :named token_correspondence_FStar.Pervasives.id))
; free var typing
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(58,4-58,12); use=FStar.Bijection.fsti(58,4-58,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Bijection.bij_self @u0 @x1) (FStar.Bijection.op_Equals_Tilde @u0 @u0 @x1 @x1)))
    :pattern ((FStar.Bijection.bij_self @u0 @x1))
    :qid typing_FStar.Bijection.bij_self))
  :named typing_FStar.Bijection.bij_self))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Pervasives.id @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.id @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.id))
  :named typing_FStar.Pervasives.id))
; typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad
;;; Fact-ids: Name FStar.Injection.cinj_id; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Pervasives.fsti(130,31-130,32); use=FStar.Injection.fsti(110,38-110,40)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x0 @u1)
     (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1))
    :pattern ((Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x0 @u1))
    :qid typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
  :named typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
; typing_Tm_abs_7c92667df112648c3153c5889692dc2e
;;; Fact-ids: Name FStar.Bijection.bij_self; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(63,25-63,27); use=FStar.Bijection.fsti(63,25-63,27)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_7c92667df112648c3153c5889692dc2e @x0 @u1)
     (Tm_arrow_10e83661e8dcbe4565dae10bba8668c1 @x0 @u1))
    :pattern ((Tm_abs_7c92667df112648c3153c5889692dc2e @x0 @u1))
    :qid typing_Tm_abs_7c92667df112648c3153c5889692dc2e))
  :named typing_Tm_abs_7c92667df112648c3153c5889692dc2e))
(push) ;; push{1
; universe local constant
(declare-fun uu___75 () Universe)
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
    :qid @kick_partial_app_6f8a52c8aa638cbee0eb870a87cdffdc))
  :named @kick_partial_app_6f8a52c8aa638cbee0eb870a87cdffdc))


(declare-fun Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(212,2-214,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f))
  :named refinement_kinding_Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(212,2-214,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x3 @u2))
      ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(212,2-214,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x3)
         ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(212,2-214,13)
         (=
          (ApplyTT @x1 @x4)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u2) @x3)
             @x3)
            (FStar.Bijection.bij_self @u2 @x3))
           @x4)))
        :qid refinement_interpretation_Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f))
  :named refinement_interpretation_Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f))
; haseq for Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(212,2-214,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f @u0 @x1))))
    :qid haseqTm_refine_ab3e8cd3101254c3643c7057acc0ad1f))
  :named haseqTm_refine_ab3e8cd3101254c3643c7057acc0ad1f))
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
    :qid @kick_partial_app_c759293bc670a6ea3a6324766408bb04))
  :named @kick_partial_app_c759293bc670a6ea3a6324766408bb04))


; Encoding query formula : forall (a: Type).
;   (* - Could not prove post-condition *)
;   (forall (x: a). x == (FStar.Bijection.bij_self a).right x) /\
;   (forall (return_val:
;       cright: (_: a -> a){forall (x: a). cright x == (FStar.Bijection.bij_self a).right x}).
;       return_val == (fun x -> x <: a) ==> (forall (x: a). x == (FStar.Bijection.bij_self a).left x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cbij_self’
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
      (HasType @x0 (Tm_type uu___75))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(212,2-214,13)
      (and
       ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(213,11-213,13)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 @x0)
          ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(213,11-213,13)
          (or
           label_1
           ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(213,11-213,13)
           (=
            @x1
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___75 uu___75) @x0)
               @x0)
              (FStar.Bijection.bij_self uu___75 @x0))
             @x1))))
         :qid @query.1))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(212,2-214,13)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_refine_ab3e8cd3101254c3643c7057acc0ad1f uu___75 @x0))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(212,2-214,13)
           (= @x1 (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x0 uu___75)))
          ;; def=FStar.Bijection.fsti(187,27-187,58); use=FStar.Bijection.fsti(214,10-214,12)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 @x0)
             ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(214,10-214,12)
             (or
              label_2
              ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(214,10-214,12)
              (=
               @x2
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___75 uu___75) @x0)
                  @x0)
                 (FStar.Bijection.bij_self uu___75 @x0))
                @x2))))
            :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.cbij_self, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Bijection.Mkcbij (Universe Universe Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkcbij_@0 (Term) Universe)
; Projector
(declare-fun FStar.Bijection.Mkcbij_@1 (Term) Universe)
; Projector
(declare-fun FStar.Bijection.Mkcbij_@a (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkcbij_@b (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkcbij_@bij (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkcbij_@cleft (Term) Term)
; Projector
(declare-fun FStar.Bijection.Mkcbij_@cright (Term) Term)
(declare-fun FStar.Bijection.__proj__Mkcbij__item__bij (Universe Universe Term Term Term) Term)
(declare-fun FStar.Bijection.__proj__Mkcbij__item__cleft (Universe Universe Term Term Term) Term)
(declare-fun FStar.Bijection.__proj__Mkcbij__item__cleft@tok (Universe Universe) Term)
(declare-fun FStar.Bijection.__proj__Mkcbij__item__cright (Universe Universe Term Term Term) Term)
(declare-fun FStar.Bijection.__proj__Mkcbij__item__cright@tok (Universe Universe) Term)
(declare-fun
 FStar.Bijection.bij_prod
 (Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Bijection.cbij (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Bijection.cbij@tok (Universe Universe) Term)
(declare-fun FStar.Bijection.op_Equals_Equals_Tilde (Universe Universe Term Term) Term)
(declare-fun
 Tm_abs_0e447ab5d2799d63860e2218cd46f064
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_3a860d49ea7ab4bcce1803f90a694446
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_67b877c50bc64689263073328cbd0a85
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_d3b53ad541f51e2ef38c7a162fb42866
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; projectee: cbij a b -> cright: (_: a -> b){forall (x: a). cright x == projectee.bij.right x}
(declare-fun Tm_arrow_20e26840937cdce590770e7872d241a3 (Universe Universe) Term)
; projectee: cbij a b -> cleft: (_: b -> a){forall (x: b). cleft x == projectee.bij.left x}
(declare-fun Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62 (Universe Universe) Term)
; x: a & c   -> squash ((let x, y =             let x, y = x in             ab.right x, cd.right y           in           ab.left x, cd.left y) ==         x)
(declare-fun
 Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; x: b & d   -> squash ((let x, y =             let x, y = x in             ab.left x, cd.left y           in           ab.right x, cd.right y) ==         x)
(declare-fun
 Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; _: 'a & 'b -> Prims.GTot ('c & 'd)
(declare-fun
 Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28
 (Universe Universe Term Term Universe Universe Term Term)
 Term)
(declare-fun Tm_refine_3244417751a7ff6e97e7d3c046cf9784 (Universe Universe Term Term Term) Term)
(declare-fun
 Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a
 (Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun
 Tm_refine_49c399a28fb0b5e93f635f2474b36839
 (Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_b2657fa2c5780f4656e741b23090d100 (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_df1ece00f1d51acc48234a5616f83434 (Universe Universe Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Bijection.Mkcbij ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 465)
  (=
   __@x0
   (FStar.Bijection.Mkcbij
    (FStar.Bijection.Mkcbij_@0 __@x0)
    (FStar.Bijection.Mkcbij_@1 __@x0)
    (FStar.Bijection.Mkcbij_@a __@x0)
    (FStar.Bijection.Mkcbij_@b __@x0)
    (FStar.Bijection.Mkcbij_@bij __@x0)
    (FStar.Bijection.Mkcbij_@cright __@x0)
    (FStar.Bijection.Mkcbij_@cleft __@x0)))))
; interpretation_Tm_arrow_20e26840937cdce590770e7872d241a3
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-186,64); use=FStar.Bijection.fsti(184,10-186,64)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_20e26840937cdce590770e7872d241a3 @u1 @u2))
     (and
      ;; def=FStar.Bijection.fsti(184,10-186,64); use=FStar.Bijection.fsti(184,10-186,64)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Bijection.cbij @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_refine_b2657fa2c5780f4656e741b23090d100 @u1 @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_20e26840937cdce590770e7872d241a3.1))
      (IsTotFun @x0)
      ;; def=FStar.Bijection.fsti(184,10-186,64); use=FStar.Bijection.fsti(184,10-186,64)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_20e26840937cdce590770e7872d241a3.2))
      ;; def=FStar.Bijection.fsti(184,10-186,64); use=FStar.Bijection.fsti(184,10-186,64)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Bijection_interpretation_Tm_arrow_20e26840937cdce590770e7872d241a3.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_20e26840937cdce590770e7872d241a3 @u1 @u2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_20e26840937cdce590770e7872d241a3))
  :named FStar.Bijection_interpretation_Tm_arrow_20e26840937cdce590770e7872d241a3))
; interpretation_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-187,60); use=FStar.Bijection.fsti(184,10-187,60)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62 @u1 @u2))
     (and
      ;; def=FStar.Bijection.fsti(184,10-187,60); use=FStar.Bijection.fsti(184,10-187,60)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Bijection.cbij @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_refine_df1ece00f1d51acc48234a5616f83434 @u2 @u1 @x4 @x3 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Bijection_interpretation_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62.1))
      (IsTotFun @x0)
      ;; def=FStar.Bijection.fsti(184,10-187,60); use=FStar.Bijection.fsti(184,10-187,60)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Bijection_interpretation_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62.2))
      ;; def=FStar.Bijection.fsti(184,10-187,60); use=FStar.Bijection.fsti(184,10-187,60)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Bijection_interpretation_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62 @u1 @u2)))
    :qid FStar.Bijection_interpretation_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62))
  :named FStar.Bijection_interpretation_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62))
; interpretation_Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x11)
          (Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a @u1 @u2 @u5 @u6 @x3 @x4 @x7 @x8 @x9 @x10 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid FStar.Bijection_interpretation_Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid FStar.Bijection_interpretation_Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301))
  :named FStar.Bijection_interpretation_Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301))
; interpretation_Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x11)
          (Tm_refine_49c399a28fb0b5e93f635f2474b36839 @u1 @u2 @u5 @u6 @x3 @x4 @x7 @x8 @x9 @x10 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid FStar.Bijection_interpretation_Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid FStar.Bijection_interpretation_Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304))
  :named FStar.Bijection_interpretation_Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304))
; interpretation_Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28
;;; Fact-ids: Name FStar.Injection.inj_prod; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Injection.fsti(63,12-63,27)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8))
     ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Injection.fsti(63,12-63,27)
     (forall ((@x9 Term))
      (! (implies
        (HasType @x9 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
        (HasType (ApplyTT @x0 @x9) (FStar.Pervasives.Native.tuple2 @u5 @u6 @x7 @x8)))
       :pattern ((ApplyTT @x0 @x9))
       :qid FStar.Injection_interpretation_Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28.1)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8)))
    :qid FStar.Injection_interpretation_Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28))
  :named FStar.Injection_interpretation_Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28))
; Constructor distinct
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 465 (Term_constr_id (FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_FStar.Bijection.Mkcbij))
  :named constructor_distinct_FStar.Bijection.Mkcbij))
; Constructor distinct
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 452 (Term_constr_id (FStar.Bijection.cbij @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Bijection.cbij @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Bijection.cbij))
  :named constructor_distinct_FStar.Bijection.cbij))
; data constructor typing elim
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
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
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Bijection.cbij @u1 @u2 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x8 (Tm_type @u1))
      (HasTypeFuel @u0 @x9 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (FStar.Bijection.op_Equals_Tilde @u1 @u2 @x8 @x9))
      (HasTypeFuel @u0 @x6 (Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc @u1 @u2 @x8 @x9 @x5))
      (HasTypeFuel @u0 @x7 (Tm_refine_3244417751a7ff6e97e7d3c046cf9784 @u2 @u1 @x9 @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Bijection.cbij @u1 @u2 @x8 @x9)))
    :qid data_elim_FStar.Bijection.Mkcbij))
  :named data_elim_FStar.Bijection.Mkcbij))
; data constructor typing intro
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (FStar.Bijection.op_Equals_Tilde @u1 @u2 @x3 @x4))
      (HasTypeFuel @u0 @x6 (Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc @u1 @u2 @x3 @x4 @x5))
      (HasTypeFuel @u0 @x7 (Tm_refine_3244417751a7ff6e97e7d3c046cf9784 @u2 @u1 @x4 @x3 @x5)))
     (HasTypeFuel
      @u0
      (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Bijection.cbij @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Bijection.cbij @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Bijection.Mkcbij@tok))
  :named data_typing_intro_FStar.Bijection.Mkcbij@tok))
; Equation for FStar.Bijection.bij_prod
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(99,4-99,12); use=FStar.Bijection.fsti(99,4-99,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (FStar.Bijection.bij_prod @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
     (FStar.Bijection.Mkbijection
      (U_max @u2 @u0)
      (U_max @u3 @u1)
      (FStar.Pervasives.Native.tuple2 @u0 @u2 @x4 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u3 @x5 @x7)
      (Tm_abs_d3b53ad541f51e2ef38c7a162fb42866 @u0 @u2 @x4 @x6 @u1 @u3 @x5 @x7 @x8 @x9)
      (Tm_abs_67b877c50bc64689263073328cbd0a85 @u1 @u3 @x5 @x7 @u0 @u2 @x4 @x6 @x8 @x9)
      (Tm_abs_0e447ab5d2799d63860e2218cd46f064 @u0 @u2 @x4 @x6 @u1 @u3 @x5 @x8 @x7 @x9)
      (Tm_abs_3a860d49ea7ab4bcce1803f90a694446 @u1 @u3 @x5 @x7 @u0 @u2 @x4 @x8 @x6 @x9)))
    :pattern ((FStar.Bijection.bij_prod @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid equation_FStar.Bijection.bij_prod))
  :named equation_FStar.Bijection.bij_prod))
; Equation for FStar.Bijection.op_Equals_Equals_Tilde
;;; Fact-ids: Name FStar.Bijection.op_Equals_Equals_Tilde; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(208,5-208,8); use=FStar.Bijection.fsti(208,5-208,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Bijection.op_Equals_Equals_Tilde @u0 @u1 @x2 @x3)
     (FStar.Bijection.cbij @u0 @u1 @x2 @x3))
    :pattern ((FStar.Bijection.op_Equals_Equals_Tilde @u0 @u1 @x2 @x3))
    :qid equation_FStar.Bijection.op_Equals_Equals_Tilde))
  :named equation_FStar.Bijection.op_Equals_Equals_Tilde))
; fresh token
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 453 (Term_constr_id (FStar.Bijection.cbij@tok @u0 @u1)))
    :pattern ((FStar.Bijection.cbij@tok @u0 @u1))
    :qid fresh_token_FStar.Bijection.cbij@tok))
  :named fresh_token_FStar.Bijection.cbij@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Bijection.cbij @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Bijection.Mkcbij @x1)
      (= @u2 (FStar.Bijection.Mkcbij_@0 @x1))
      (= @u3 (FStar.Bijection.Mkcbij_@1 @x1))
      (= @x4 (FStar.Bijection.Mkcbij_@a @x1))
      (= @x5 (FStar.Bijection.Mkcbij_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Bijection.cbij @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Bijection.cbij))
  :named fuel_guarded_inversion_FStar.Bijection.cbij))
; function token typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,2-187,7); use=FStar.Bijection.fsti(187,2-187,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1)
     (Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62 @u0 @u1))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1))
    :qid function_token_typing_FStar.Bijection.__proj__Mkcbij__item__cleft))
  :named function_token_typing_FStar.Bijection.__proj__Mkcbij__item__cleft))
; function token typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,2-186,8); use=FStar.Bijection.fsti(186,2-186,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1)
     (Tm_arrow_20e26840937cdce590770e7872d241a3 @u0 @u1))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1))
    :qid function_token_typing_FStar.Bijection.__proj__Mkcbij__item__cright))
  :named function_token_typing_FStar.Bijection.__proj__Mkcbij__item__cright))
; haseq for Tm_refine_3244417751a7ff6e97e7d3c046cf9784
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,9-187,60); use=FStar.Bijection.fsti(187,9-187,60)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_3244417751a7ff6e97e7d3c046cf9784 @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_3244417751a7ff6e97e7d3c046cf9784 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_3244417751a7ff6e97e7d3c046cf9784))
  :named haseqTm_refine_3244417751a7ff6e97e7d3c046cf9784))
; haseq for Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))))
    :qid haseqTm_refine_44d960e2b37d6adc49fbbd14d8e8a99a))
  :named haseqTm_refine_44d960e2b37d6adc49fbbd14d8e8a99a))
; haseq for Tm_refine_49c399a28fb0b5e93f635f2474b36839
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_49c399a28fb0b5e93f635f2474b36839 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_49c399a28fb0b5e93f635f2474b36839 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))))
    :qid haseqTm_refine_49c399a28fb0b5e93f635f2474b36839))
  :named haseqTm_refine_49c399a28fb0b5e93f635f2474b36839))
; haseq for Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(186,10-186,64)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_4fe4254342947ea1e9e10c60d07b9dbc))
  :named haseqTm_refine_4fe4254342947ea1e9e10c60d07b9dbc))
; haseq for Tm_refine_b2657fa2c5780f4656e741b23090d100
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(186,10-186,64)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_b2657fa2c5780f4656e741b23090d100 @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_b2657fa2c5780f4656e741b23090d100 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b2657fa2c5780f4656e741b23090d100))
  :named haseqTm_refine_b2657fa2c5780f4656e741b23090d100))
; haseq for Tm_refine_df1ece00f1d51acc48234a5616f83434
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,9-187,60); use=FStar.Bijection.fsti(187,9-187,60)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_df1ece00f1d51acc48234a5616f83434 @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_df1ece00f1d51acc48234a5616f83434 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_df1ece00f1d51acc48234a5616f83434))
  :named haseqTm_refine_df1ece00f1d51acc48234a5616f83434))
; interpretation_Tm_abs_0e447ab5d2799d63860e2218cd46f064
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(106,24-108,38); use=FStar.Bijection.fsti(106,24-108,38)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_0e447ab5d2799d63860e2218cd46f064 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     Tm_unit)
    :pattern
     ((ApplyTT
       (Tm_abs_0e447ab5d2799d63860e2218cd46f064 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_0e447ab5d2799d63860e2218cd46f064))
  :named interpretation_Tm_abs_0e447ab5d2799d63860e2218cd46f064))
; interpretation_Tm_abs_3a860d49ea7ab4bcce1803f90a694446
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(103,24-105,38); use=FStar.Bijection.fsti(103,24-105,38)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_3a860d49ea7ab4bcce1803f90a694446 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     Tm_unit)
    :pattern
     ((ApplyTT
       (Tm_abs_3a860d49ea7ab4bcce1803f90a694446 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_3a860d49ea7ab4bcce1803f90a694446))
  :named interpretation_Tm_abs_3a860d49ea7ab4bcce1803f90a694446))
; interpretation_Tm_abs_67b877c50bc64689263073328cbd0a85
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(102,24-102,46); use=FStar.Bijection.fsti(102,24-102,46)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_67b877c50bc64689263073328cbd0a85 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     (let ((@lb11 @x0))
      (FStar.Pervasives.Native.Mktuple2
       @u5
       @u6
       @x7
       @x8
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u5 @u1) @x7) @x3)
         @x9)
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb11))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u6 @u2) @x8) @x4)
         @x10)
        (FStar.Pervasives.Native.Mktuple2_@_2 @lb11)))))
    :pattern
     ((ApplyTT
       (Tm_abs_67b877c50bc64689263073328cbd0a85 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_67b877c50bc64689263073328cbd0a85))
  :named interpretation_Tm_abs_67b877c50bc64689263073328cbd0a85))
; interpretation_Tm_abs_d3b53ad541f51e2ef38c7a162fb42866
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(101,25-101,49); use=FStar.Bijection.fsti(101,25-101,49)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_d3b53ad541f51e2ef38c7a162fb42866 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     (let ((@lb11 @x0))
      (FStar.Pervasives.Native.Mktuple2
       @u5
       @u6
       @x7
       @x8
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u1 @u5) @x3) @x7)
         @x9)
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb11))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u6) @x4) @x8)
         @x10)
        (FStar.Pervasives.Native.Mktuple2_@_2 @lb11)))))
    :pattern
     ((ApplyTT
       (Tm_abs_d3b53ad541f51e2ef38c7a162fb42866 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_d3b53ad541f51e2ef38c7a162fb42866))
  :named interpretation_Tm_abs_d3b53ad541f51e2ef38c7a162fb42866))
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! (and
   ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Bijection.cbij@tok @u0 @u1))
     :pattern ((FStar.Bijection.cbij@tok @u0 @u1))
     :qid kinding_FStar.Bijection.cbij@tok))
   ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Bijection.cbij@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Bijection.cbij@tok @u0 @u1) @x2))
     :qid kinding_FStar.Bijection.cbij@tok.1))
   ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Bijection.cbij @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Bijection.cbij @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Bijection.cbij@tok.2)))
  :named kinding_FStar.Bijection.cbij@tok))
; kinding_Tm_arrow_20e26840937cdce590770e7872d241a3
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-186,64); use=FStar.Bijection.fsti(184,10-186,64)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_20e26840937cdce590770e7872d241a3 @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_20e26840937cdce590770e7872d241a3 @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_20e26840937cdce590770e7872d241a3))
  :named kinding_Tm_arrow_20e26840937cdce590770e7872d241a3))
; kinding_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-187,60); use=FStar.Bijection.fsti(184,10-187,60)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62 @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62 @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62))
  :named kinding_Tm_arrow_3bce9913fbea79b62ddbe036ed6a1e62))
; kinding_Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301))
  :named kinding_Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301))
; kinding_Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304))
  :named kinding_Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304))
; kinding_Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28
;;; Fact-ids: Name FStar.Injection.inj_prod; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,53-54,65); use=FStar.Injection.fsti(63,12-63,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
     (Tm_type (U_max (U_max (U_max @u5 @u0) @u1) @u4)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u5 @u0) @u1) @u4))))
    :qid kinding_Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28))
  :named kinding_Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28))
; Projector equation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(185,2-185,5); use=FStar.Bijection.fsti(185,2-185,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__bij @u0 @u1 @x2 @x3 @x4)
     (FStar.Bijection.Mkcbij_@bij @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__bij @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Bijection.Mkcbij_@bij))
  :named proj_equation_FStar.Bijection.Mkcbij_@bij))
; Projector equation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,2-187,7); use=FStar.Bijection.fsti(187,2-187,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4)
     (FStar.Bijection.Mkcbij_@cleft @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Bijection.Mkcbij_@cleft))
  :named proj_equation_FStar.Bijection.Mkcbij_@cleft))
; Projector equation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,2-186,8); use=FStar.Bijection.fsti(186,2-186,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4)
     (FStar.Bijection.Mkcbij_@cright @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Bijection.Mkcbij_@cright))
  :named proj_equation_FStar.Bijection.Mkcbij_@cright))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (FStar.Bijection.Mkcbij_@0 (FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6)) @u0)
    :pattern ((FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Bijection.Mkcbij_@0))
  :named projection_inverse_FStar.Bijection.Mkcbij_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (FStar.Bijection.Mkcbij_@1 (FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6)) @u1)
    :pattern ((FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Bijection.Mkcbij_@1))
  :named projection_inverse_FStar.Bijection.Mkcbij_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (FStar.Bijection.Mkcbij_@a (FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6)) @x2)
    :pattern ((FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Bijection.Mkcbij_@a))
  :named projection_inverse_FStar.Bijection.Mkcbij_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (FStar.Bijection.Mkcbij_@b (FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6)) @x3)
    :pattern ((FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Bijection.Mkcbij_@b))
  :named projection_inverse_FStar.Bijection.Mkcbij_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (FStar.Bijection.Mkcbij_@bij (FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6)) @x4)
    :pattern ((FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Bijection.Mkcbij_@bij))
  :named projection_inverse_FStar.Bijection.Mkcbij_@bij))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (FStar.Bijection.Mkcbij_@cleft (FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6)) @x6)
    :pattern ((FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Bijection.Mkcbij_@cleft))
  :named projection_inverse_FStar.Bijection.Mkcbij_@cleft))
; Projection inverse
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= (FStar.Bijection.Mkcbij_@cright (FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6)) @x5)
    :pattern ((FStar.Bijection.Mkcbij @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Bijection.Mkcbij_@cright))
  :named projection_inverse_FStar.Bijection.Mkcbij_@cright))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,9-187,60); use=FStar.Bijection.fsti(187,9-187,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3244417751a7ff6e97e7d3c046cf9784 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u2 @u3))
      ;; def=FStar.Bijection.fsti(187,27-187,58); use=FStar.Bijection.fsti(187,27-187,58)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(187,37-187,58)
         (=
          (ApplyTT @x1 @x7)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u3 @u2) @x5) @x4)
            @x6)
           @x7)))
        :qid refinement_interpretation_Tm_refine_3244417751a7ff6e97e7d3c046cf9784.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3244417751a7ff6e97e7d3c046cf9784 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_3244417751a7ff6e97e7d3c046cf9784))
  :named refinement_interpretation_Tm_refine_3244417751a7ff6e97e7d3c046cf9784))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(101,2-108,40)
      (=
       (let
         ((@lb13
           (let ((@lb13 @x12))
            (FStar.Pervasives.Native.Mktuple2
             @u4
             @u5
             @x8
             @x10
             (ApplyTT
              (FStar.Bijection.__proj__Mkbijection__item__right @u2 @u4 @x6 @x8 @x9)
              (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
             (ApplyTT
              (FStar.Bijection.__proj__Mkbijection__item__right @u3 @u5 @x7 @x10 @x11)
              (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))))))
        (FStar.Pervasives.Native.Mktuple2
         @u2
         @u3
         @x6
         @x7
         (ApplyTT
          (FStar.Bijection.__proj__Mkbijection__item__left @u2 @u4 @x6 @x8 @x9)
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
         (ApplyTT
          (FStar.Bijection.__proj__Mkbijection__item__left @u3 @u5 @x7 @x10 @x11)
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))))
       @x12)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid refinement_interpretation_Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a))
  :named refinement_interpretation_Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_49c399a28fb0b5e93f635f2474b36839 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(101,2-108,40)
      (=
       (let
         ((@lb13
           (let ((@lb13 @x12))
            (FStar.Pervasives.Native.Mktuple2
             @u4
             @u5
             @x8
             @x10
             (ApplyTT
              (FStar.Bijection.__proj__Mkbijection__item__left @u4 @u2 @x8 @x6 @x9)
              (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
             (ApplyTT
              (FStar.Bijection.__proj__Mkbijection__item__left @u5 @u3 @x10 @x7 @x11)
              (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))))))
        (FStar.Pervasives.Native.Mktuple2
         @u2
         @u3
         @x6
         @x7
         (ApplyTT
          (FStar.Bijection.__proj__Mkbijection__item__right @u4 @u2 @x8 @x6 @x9)
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb13))
         (ApplyTT
          (FStar.Bijection.__proj__Mkbijection__item__right @u5 @u3 @x10 @x7 @x11)
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb13))))
       @x12)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_49c399a28fb0b5e93f635f2474b36839 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid refinement_interpretation_Tm_refine_49c399a28fb0b5e93f635f2474b36839))
  :named refinement_interpretation_Tm_refine_49c399a28fb0b5e93f635f2474b36839))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(186,10-186,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u2 @u3))
      ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(186,29-186,62)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(186,39-186,62)
         (=
          (ApplyTT @x1 @x7)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u3) @x4)
             @x5)
            @x6)
           @x7)))
        :qid refinement_interpretation_Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc))
  :named refinement_interpretation_Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(186,10-186,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b2657fa2c5780f4656e741b23090d100 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u2 @u3))
      ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(186,29-186,62)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(186,39-186,62)
         (=
          (ApplyTT @x1 @x7)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u3) @x4)
             @x5)
            (FStar.Bijection.__proj__Mkcbij__item__bij @u2 @u3 @x4 @x5 @x6))
           @x7)))
        :qid refinement_interpretation_Tm_refine_b2657fa2c5780f4656e741b23090d100.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b2657fa2c5780f4656e741b23090d100 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b2657fa2c5780f4656e741b23090d100))
  :named refinement_interpretation_Tm_refine_b2657fa2c5780f4656e741b23090d100))
; refinement_interpretation
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,9-187,60); use=FStar.Bijection.fsti(187,9-187,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_df1ece00f1d51acc48234a5616f83434 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u2 @u3))
      ;; def=FStar.Bijection.fsti(187,27-187,58); use=FStar.Bijection.fsti(187,27-187,58)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(187,37-187,58)
         (=
          (ApplyTT @x1 @x7)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u3 @u2) @x5) @x4)
            (FStar.Bijection.__proj__Mkcbij__item__bij @u3 @u2 @x5 @x4 @x6))
           @x7)))
        :qid refinement_interpretation_Tm_refine_df1ece00f1d51acc48234a5616f83434.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_df1ece00f1d51acc48234a5616f83434 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_df1ece00f1d51acc48234a5616f83434))
  :named refinement_interpretation_Tm_refine_df1ece00f1d51acc48234a5616f83434))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,9-187,60); use=FStar.Bijection.fsti(187,9-187,60)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_3244417751a7ff6e97e7d3c046cf9784 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_3244417751a7ff6e97e7d3c046cf9784 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_3244417751a7ff6e97e7d3c046cf9784))
  :named refinement_kinding_Tm_refine_3244417751a7ff6e97e7d3c046cf9784))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a))
  :named refinement_kinding_Tm_refine_44d960e2b37d6adc49fbbd14d8e8a99a))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(101,2-108,40)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_refine_49c399a28fb0b5e93f635f2474b36839 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_49c399a28fb0b5e93f635f2474b36839 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_49c399a28fb0b5e93f635f2474b36839))
  :named refinement_kinding_Tm_refine_49c399a28fb0b5e93f635f2474b36839))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(186,10-186,64)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc))
  :named refinement_kinding_Tm_refine_4fe4254342947ea1e9e10c60d07b9dbc))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(186,10-186,64)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_b2657fa2c5780f4656e741b23090d100 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_b2657fa2c5780f4656e741b23090d100 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_b2657fa2c5780f4656e741b23090d100))
  :named refinement_kinding_Tm_refine_b2657fa2c5780f4656e741b23090d100))
; refinement kinding
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,9-187,60); use=FStar.Bijection.fsti(187,9-187,60)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_df1ece00f1d51acc48234a5616f83434 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_df1ece00f1d51acc48234a5616f83434 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_df1ece00f1d51acc48234a5616f83434))
  :named refinement_kinding_Tm_refine_df1ece00f1d51acc48234a5616f83434))
; subterm ordering
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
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
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Bijection.cbij @u1 @u2 @x8 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Bijection.Mkcbij @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Bijection.cbij @u1 @u2 @x8 @x9)))
    :qid subterm_ordering_FStar.Bijection.Mkcbij))
  :named subterm_ordering_FStar.Bijection.Mkcbij))
; Name-token correspondence
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,2-187,7); use=FStar.Bijection.fsti(187,2-187,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Bijection.fsti(187,2-187,7); use=FStar.Bijection.fsti(187,2-187,7)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Bijection.__proj__Mkcbij__item__cleft.1))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1))
    :qid token_correspondence_FStar.Bijection.__proj__Mkcbij__item__cleft))
  :named token_correspondence_FStar.Bijection.__proj__Mkcbij__item__cleft))
; Name-token correspondence
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,2-186,8); use=FStar.Bijection.fsti(186,2-186,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Bijection.fsti(186,2-186,8); use=FStar.Bijection.fsti(186,2-186,8)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Bijection.__proj__Mkcbij__item__cright.1))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1))
    :qid token_correspondence_FStar.Bijection.__proj__Mkcbij__item__cright))
  :named token_correspondence_FStar.Bijection.__proj__Mkcbij__item__cright))
; name-token correspondence
;;; Fact-ids: Name FStar.Bijection.cbij; Namespace FStar.Bijection; Name FStar.Bijection.Mkcbij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(184,10-184,14); use=FStar.Bijection.fsti(184,10-184,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Bijection.cbij@tok @u0 @u1) @x2) @x3)
     (FStar.Bijection.cbij @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Bijection.cbij@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Bijection.cbij @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Bijection.cbij@tok))
  :named token_correspondence_FStar.Bijection.cbij@tok))
; free var typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__bij; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(185,2-185,5); use=FStar.Bijection.fsti(185,2-185,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.cbij @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.__proj__Mkcbij__item__bij @u0 @u1 @x2 @x3 @x4)
      (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__bij @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.__proj__Mkcbij__item__bij))
  :named typing_FStar.Bijection.__proj__Mkcbij__item__bij))
; free var typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cleft; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(187,2-187,7); use=FStar.Bijection.fsti(187,2-187,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.cbij @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4)
      (Tm_refine_df1ece00f1d51acc48234a5616f83434 @u1 @u0 @x3 @x2 @x4)))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.__proj__Mkcbij__item__cleft))
  :named typing_FStar.Bijection.__proj__Mkcbij__item__cleft))
; free var typing
;;; Fact-ids: Name FStar.Bijection.__proj__Mkcbij__item__cright; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(186,2-186,8); use=FStar.Bijection.fsti(186,2-186,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.cbij @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4)
      (Tm_refine_b2657fa2c5780f4656e741b23090d100 @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Bijection.__proj__Mkcbij__item__cright))
  :named typing_FStar.Bijection.__proj__Mkcbij__item__cright))
; free var typing
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(99,4-99,12); use=FStar.Bijection.fsti(99,4-99,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x4 @x5))
      (HasType @x9 (FStar.Bijection.op_Equals_Tilde @u2 @u3 @x6 @x7)))
     (HasType
      (FStar.Bijection.bij_prod @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Bijection.op_Equals_Tilde
       (U_max @u2 @u0)
       (U_max @u3 @u1)
       (FStar.Pervasives.Native.tuple2 @u0 @u2 @x4 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u3 @x5 @x7))))
    :pattern ((FStar.Bijection.bij_prod @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_FStar.Bijection.bij_prod))
  :named typing_FStar.Bijection.bij_prod))
; free var typing
;;; Fact-ids: Name FStar.Bijection.op_Equals_Equals_Tilde; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(208,5-208,8); use=FStar.Bijection.fsti(208,5-208,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (FStar.Bijection.op_Equals_Equals_Tilde @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.Bijection.op_Equals_Equals_Tilde @u0 @u1 @x2 @x3))
    :qid typing_FStar.Bijection.op_Equals_Equals_Tilde))
  :named typing_FStar.Bijection.op_Equals_Equals_Tilde))
; typing_Tm_abs_0e447ab5d2799d63860e2218cd46f064
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(106,24-108,38); use=FStar.Bijection.fsti(106,24-108,38)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_0e447ab5d2799d63860e2218cd46f064 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_arrow_3d52c7c955a8c58b933e5bf9c60ba301 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :pattern ((Tm_abs_0e447ab5d2799d63860e2218cd46f064 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_0e447ab5d2799d63860e2218cd46f064))
  :named typing_Tm_abs_0e447ab5d2799d63860e2218cd46f064))
; typing_Tm_abs_3a860d49ea7ab4bcce1803f90a694446
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(103,24-105,38); use=FStar.Bijection.fsti(103,24-105,38)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_3a860d49ea7ab4bcce1803f90a694446 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_arrow_c3f48e1aeb5707cf2e76d8969f829304 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :pattern ((Tm_abs_3a860d49ea7ab4bcce1803f90a694446 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_3a860d49ea7ab4bcce1803f90a694446))
  :named typing_Tm_abs_3a860d49ea7ab4bcce1803f90a694446))
; typing_Tm_abs_67b877c50bc64689263073328cbd0a85
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(102,24-102,46); use=FStar.Bijection.fsti(102,24-102,46)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_67b877c50bc64689263073328cbd0a85 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7))
    :pattern ((Tm_abs_67b877c50bc64689263073328cbd0a85 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_67b877c50bc64689263073328cbd0a85))
  :named typing_Tm_abs_67b877c50bc64689263073328cbd0a85))
; typing_Tm_abs_d3b53ad541f51e2ef38c7a162fb42866
;;; Fact-ids: Name FStar.Bijection.bij_prod; Namespace FStar.Bijection
(assert
 (! ;; def=FStar.Bijection.fsti(101,25-101,49); use=FStar.Bijection.fsti(101,25-101,49)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_d3b53ad541f51e2ef38c7a162fb42866 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_ghost_arrow_207425fdf5fe7cd3a9bb812ceb807d28 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7))
    :pattern ((Tm_abs_d3b53ad541f51e2ef38c7a162fb42866 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_d3b53ad541f51e2ef38c7a162fb42866))
  :named typing_Tm_abs_d3b53ad541f51e2ef38c7a162fb42866))
(push) ;; push{1
; universe local constant
(declare-fun uu___489 () Universe)
; universe local constant
(declare-fun uu___490 () Universe)
; universe local constant
(declare-fun uu___491 () Universe)
; universe local constant
(declare-fun uu___492 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_ab7e0f335a5632079bf8bdda78a66137))
  :named @kick_partial_app_ab7e0f335a5632079bf8bdda78a66137))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_622d239683bdba174210a5b9dd0f03ab))
  :named @kick_partial_app_622d239683bdba174210a5b9dd0f03ab))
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
    :qid @kick_partial_app_817a75fbb37ec398253c29852c5e8c94))
  :named @kick_partial_app_817a75fbb37ec398253c29852c5e8c94))
; _: a & c -> b & d
(declare-fun
 Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387
 (Universe Universe Term Term Universe Universe Term Term)
 Term)
; kinding_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(99,65-99,79); use=FStar.Bijection.fsti(220,2-222,51)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
     (Tm_type (U_max (U_max (U_max @u0 @u5) @u1) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u0 @u5) @u1) @u4))))
    :qid kinding_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387))
  :named kinding_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(99,65-99,79); use=FStar.Bijection.fsti(220,2-222,51)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387))
  :named FStar.Bijection_pre_typing_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387))
; interpretation_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(99,65-99,79); use=FStar.Bijection.fsti(220,2-222,51)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8))
     (and
      ;; def=FStar.Bijection.fsti(99,65-99,79); use=FStar.Bijection.fsti(220,2-222,51)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x9) (FStar.Pervasives.Native.tuple2 @u5 @u6 @x7 @x8)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Bijection_interpretation_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8)))
    :qid FStar.Bijection_interpretation_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387))
  :named FStar.Bijection_interpretation_Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387))

(declare-fun
 Tm_refine_ee882ccd0781d110918a95da9f15157b
 (Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(220,2-222,51)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_ee882ccd0781d110918a95da9f15157b @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max (U_max (U_max @u0 @u3) @u1) @u2)))
    :pattern
     ((HasType
       (Tm_refine_ee882ccd0781d110918a95da9f15157b @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max (U_max (U_max @u0 @u3) @u1) @u2))))
    :qid refinement_kinding_Tm_refine_ee882ccd0781d110918a95da9f15157b))
  :named refinement_kinding_Tm_refine_ee882ccd0781d110918a95da9f15157b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(220,2-222,51)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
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
      (Tm_refine_ee882ccd0781d110918a95da9f15157b @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u2 @u3 @x6 @x7 @u4 @u5 @x8 @x9))
      ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(220,2-222,51)
      (forall ((@x12 Term))
       (! (implies
         (HasType @x12 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x6 @x7))
         ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(220,2-222,51)
         (=
          (ApplyTT @x1 @x12)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Bijection.__proj__Mkbijection__item__right@tok (U_max @u2 @u3) (U_max @u4 @u5))
              (FStar.Pervasives.Native.tuple2 @u2 @u3 @x6 @x7))
             (FStar.Pervasives.Native.tuple2 @u4 @u5 @x8 @x9))
            (FStar.Bijection.bij_prod
             @u2
             @u4
             @u3
             @u5
             @x6
             @x8
             @x7
             @x9
             (FStar.Bijection.__proj__Mkcbij__item__bij @u2 @u4 @x6 @x8 @x10)
             (FStar.Bijection.__proj__Mkcbij__item__bij @u3 @u5 @x7 @x9 @x11)))
           @x12)))
        :qid refinement_interpretation_Tm_refine_ee882ccd0781d110918a95da9f15157b.1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_ee882ccd0781d110918a95da9f15157b @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_ee882ccd0781d110918a95da9f15157b))
  :named refinement_interpretation_Tm_refine_ee882ccd0781d110918a95da9f15157b))
; haseq for Tm_refine_ee882ccd0781d110918a95da9f15157b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(220,2-222,51)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max (U_max @u0 @u3) @u1) @u2)
       (Tm_refine_ee882ccd0781d110918a95da9f15157b @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid
      (Prims.hasEq
       (U_max (U_max (U_max @u0 @u3) @u1) @u2)
       (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u0 @u1 @x4 @x5 @u2 @u3 @x6 @x7))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max (U_max @u0 @u3) @u1) @u2)
        (Tm_refine_ee882ccd0781d110918a95da9f15157b @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_ee882ccd0781d110918a95da9f15157b))
  :named haseqTm_refine_ee882ccd0781d110918a95da9f15157b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_52ab2fc927058bf45e099d2ac4b58024))
  :named @kick_partial_app_52ab2fc927058bf45e099d2ac4b58024))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_93873597cfa1407d6f24efb22088c922))
  :named @kick_partial_app_93873597cfa1407d6f24efb22088c922))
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
    :qid @kick_partial_app_8c2f048d88cbdd73ad2e039238816fe7))
  :named @kick_partial_app_8c2f048d88cbdd73ad2e039238816fe7))



(declare-fun
 Tm_abs_129a1430f0e031848c55c49720ba84f4
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; typing_Tm_abs_129a1430f0e031848c55c49720ba84f4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(221,26-221,52); use=FStar.Bijection.fsti(221,26-221,52)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_129a1430f0e031848c55c49720ba84f4 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_arrow_96a5ab8a6bfdda7326a9cd08e5a00387 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7))
    :pattern ((Tm_abs_129a1430f0e031848c55c49720ba84f4 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_129a1430f0e031848c55c49720ba84f4))
  :named typing_Tm_abs_129a1430f0e031848c55c49720ba84f4))
; interpretation_Tm_abs_129a1430f0e031848c55c49720ba84f4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(221,26-221,52); use=FStar.Bijection.fsti(221,26-221,52)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_129a1430f0e031848c55c49720ba84f4 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     (let ((@lb11 @x0))
      (FStar.Pervasives.Native.Mktuple2
       @u5
       @u6
       @x7
       @x8
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u1 @u5) @x3) @x7)
         @x9)
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb11))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u2 @u6) @x4) @x8)
         @x10)
        (FStar.Pervasives.Native.Mktuple2_@_2 @lb11)))))
    :pattern
     ((ApplyTT
       (Tm_abs_129a1430f0e031848c55c49720ba84f4 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_129a1430f0e031848c55c49720ba84f4))
  :named interpretation_Tm_abs_129a1430f0e031848c55c49720ba84f4))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (d: Type) (ab: a ==~ b) (cd: c ==~ d).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & c ==>
;     (forall (return_val: Type).
;         return_val == b & d ==>
;         (forall (return_val: a & c =~ b & d).
;             return_val == FStar.Bijection.bij_prod ab.bij cd.bij ==>
;             (forall (x: a & c).
;                 (let x, y = x in
;                   ab.cright x, cd.cright y) ==
;                 (FStar.Bijection.bij_prod ab.bij cd.bij).right x) /\
;             (forall (any_result:
;                 cright:
;                 (_: a & c -> b & d)
;                   {forall (x: a & c). cright x == (FStar.Bijection.bij_prod ab.bij cd.bij).right x})
;               .
;                 (fun _ ->
;                     (let x, y = _ in
;                       ab.cright x, cd.cright y)
;                     <:
;                     b & d) ==
;                 any_result ==>
;                 (forall (x: b & d).
;                     (let x, y = x in
;                       ab.cleft x, cd.cleft y) ==
;                     (FStar.Bijection.bij_prod ab.bij cd.bij).left x))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cbij_prod’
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
       (HasType @x0 (Tm_type uu___489))
       (HasType @x1 (Tm_type uu___490))
       (HasType @x2 (Tm_type uu___491))
       (HasType @x3 (Tm_type uu___492))
       (HasType @x4 (FStar.Bijection.op_Equals_Equals_Tilde uu___489 uu___490 @x0 @x1))
       (HasType @x5 (FStar.Bijection.op_Equals_Equals_Tilde uu___491 uu___492 @x2 @x3)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(220,2-222,51)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type (U_max uu___489 uu___491)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(220,2-222,51)
          (= @x6 (FStar.Pervasives.Native.tuple2 uu___489 uu___491 @x0 @x2)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(220,2-222,51)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max uu___490 uu___492)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(220,2-222,51)
             (= @x7 (FStar.Pervasives.Native.tuple2 uu___490 uu___492 @x1 @x3)))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(220,2-222,51)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType
                 @x8
                 (FStar.Bijection.op_Equals_Tilde
                  (U_max uu___489 uu___491)
                  (U_max uu___490 uu___492)
                  (FStar.Pervasives.Native.tuple2 uu___489 uu___491 @x0 @x2)
                  (FStar.Pervasives.Native.tuple2 uu___490 uu___492 @x1 @x3)))
                ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(220,2-222,51)
                (=
                 @x8
                 (FStar.Bijection.bij_prod
                  uu___489
                  uu___490
                  uu___491
                  uu___492
                  @x0
                  @x1
                  @x2
                  @x3
                  (FStar.Bijection.__proj__Mkcbij__item__bij uu___489 uu___490 @x0 @x1 @x4)
                  (FStar.Bijection.__proj__Mkcbij__item__bij uu___491 uu___492 @x2 @x3 @x5))))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(220,2-222,51)
               (and
                ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(221,26-221,52)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 (FStar.Pervasives.Native.tuple2 uu___489 uu___491 @x0 @x2))
                   ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(221,26-221,52)
                   (or
                    label_1
                    ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(221,26-221,52)
                    (=
                     (let ((@lb10 @x9))
                      (FStar.Pervasives.Native.Mktuple2
                       uu___490
                       uu___492
                       @x1
                       @x3
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Bijection.__proj__Mkcbij__item__cright@tok uu___489 uu___490)
                           @x0)
                          @x1)
                         @x4)
                        (FStar.Pervasives.Native.Mktuple2_@_1 @lb10))
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Bijection.__proj__Mkcbij__item__cright@tok uu___491 uu___492)
                           @x2)
                          @x3)
                         @x5)
                        (FStar.Pervasives.Native.Mktuple2_@_2 @lb10))))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Bijection.__proj__Mkbijection__item__right@tok
                          (U_max uu___489 uu___491)
                          (U_max uu___490 uu___492))
                         (FStar.Pervasives.Native.tuple2 uu___489 uu___491 @x0 @x2))
                        (FStar.Pervasives.Native.tuple2 uu___490 uu___492 @x1 @x3))
                       (FStar.Bijection.bij_prod
                        uu___489
                        uu___490
                        uu___491
                        uu___492
                        @x0
                        @x1
                        @x2
                        @x3
                        (FStar.Bijection.__proj__Mkcbij__item__bij uu___489 uu___490 @x0 @x1 @x4)
                        (FStar.Bijection.__proj__Mkcbij__item__bij uu___491 uu___492 @x2 @x3 @x5)))
                      @x9))))
                  :qid @query.4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(220,2-222,51)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType
                     @x9
                     (Tm_refine_ee882ccd0781d110918a95da9f15157b
                      uu___489
                      uu___491
                      uu___490
                      uu___492
                      @x0
                      @x2
                      @x1
                      @x3
                      @x4
                      @x5))
                    ;; def=FStar.Bijection.fsti(186,2-221,52); use=FStar.Bijection.fsti(220,2-222,51)
                    (=
                     (Tm_abs_129a1430f0e031848c55c49720ba84f4
                      uu___489
                      uu___491
                      @x0
                      @x2
                      uu___490
                      uu___492
                      @x1
                      @x3
                      @x4
                      @x5)
                     @x9))
                   ;; def=FStar.Bijection.fsti(187,27-187,58); use=FStar.Bijection.fsti(222,25-222,49)
                   (forall ((@x10 Term))
                    (! (implies
                      (HasType @x10 (FStar.Pervasives.Native.tuple2 uu___490 uu___492 @x1 @x3))
                      ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(222,25-222,49)
                      (or
                       label_2
                       ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(222,25-222,49)
                       (=
                        (let ((@lb11 @x10))
                         (FStar.Pervasives.Native.Mktuple2
                          uu___489
                          uu___491
                          @x0
                          @x2
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.Bijection.__proj__Mkcbij__item__cleft@tok uu___489 uu___490)
                              @x0)
                             @x1)
                            @x4)
                           (FStar.Pervasives.Native.Mktuple2_@_1 @lb11))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.Bijection.__proj__Mkcbij__item__cleft@tok uu___491 uu___492)
                              @x2)
                             @x3)
                            @x5)
                           (FStar.Pervasives.Native.Mktuple2_@_2 @lb11))))
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Bijection.__proj__Mkbijection__item__left@tok
                             (U_max uu___489 uu___491)
                             (U_max uu___490 uu___492))
                            (FStar.Pervasives.Native.tuple2 uu___489 uu___491 @x0 @x2))
                           (FStar.Pervasives.Native.tuple2 uu___490 uu___492 @x1 @x3))
                          (FStar.Bijection.bij_prod
                           uu___489
                           uu___490
                           uu___491
                           uu___492
                           @x0
                           @x1
                           @x2
                           @x3
                           (FStar.Bijection.__proj__Mkcbij__item__bij uu___489 uu___490 @x0 @x1 @x4)
                           (FStar.Bijection.__proj__Mkcbij__item__bij uu___491 uu___492 @x2 @x3 @x5)))
                         @x10))))
                     :qid @query.6)))
                  :qid @query.5))))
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

; QUERY ID: (FStar.Bijection.cbij_prod, 1)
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
(declare-fun
 Tm_abs_a6f256f656d63ff2628546f6d6bf20e2
 (Term Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_f24714c538deadfa7e2d4f63e7a3f106
 (Term Universe Universe Universe Term Term Term Term)
 Term)
; x: a -> squash (projectee.left (projectee.right x) == x)
(declare-fun Tm_arrow_627bcf56012300e4469ebee878e555ad (Term Universe Universe Term Term) Term)
; y: b -> squash (projectee.right (projectee.left y) == y)
(declare-fun Tm_arrow_639fb86eafca03dd3a88807b06edb60c (Term Universe Universe Term Term) Term)
; x: a -> squash (oo ab.left bc.left (oo bc.right ab.right x) == x)
(declare-fun
 Tm_arrow_6d70ea484beaf6c8164131b69e23fefc
 (Term Universe Universe Universe Term Term Term Term)
 Term)
; projectee: bijection a b -> Prims.GTot (y: b -> squash (projectee.right (projectee.left y) == y))
(declare-fun Tm_arrow_7e2f3121fc8515c5f33b8c4173de207e (Universe Universe) Term)
; projectee: bijection a b -> Prims.GTot (x: a -> squash (projectee.left (projectee.right x) == x))
(declare-fun Tm_arrow_d56333a8396b1b84e7de7c0febdd324e (Universe Universe) Term)
; x: c -> squash (oo bc.right ab.right (oo ab.left bc.left x) == x)
(declare-fun
 Tm_arrow_f860afbfa24e6893dcdb9c1d03f55c62
 (Term Universe Universe Universe Term Term Term Term)
 Term)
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
    :qid @kick_partial_app_05e79c4f650a559619db0e67200530bc))
  :named @kick_partial_app_05e79c4f650a559619db0e67200530bc))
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
    :qid @kick_partial_app_1d9594d5c5feb64ec013ed4f57eea74a))
  :named @kick_partial_app_1d9594d5c5feb64ec013ed4f57eea74a))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.cbij_prod; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_8c0f4af9e7cb467d50e9f5224cfe78f9))
  :named @kick_partial_app_8c0f4af9e7cb467d50e9f5224cfe78f9))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.cbij_prod; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_cdeeceabef6ff7c91172c22ffce8da3a))
  :named @kick_partial_app_cdeeceabef6ff7c91172c22ffce8da3a))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.cbij_prod; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_d62d5636f81eaf847dcccfdbf9a07c6e))
  :named @kick_partial_app_d62d5636f81eaf847dcccfdbf9a07c6e))
; kick_partial_app
;;; Fact-ids: Name FStar.Bijection.cbij_prod; Namespace FStar.Bijection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_dd82d60e0f746734aba2a62b46f4d537))
  :named @kick_partial_app_dd82d60e0f746734aba2a62b46f4d537))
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
(declare-fun uu___281 () Universe)
; universe local constant
(declare-fun uu___282 () Universe)
; universe local constant
(declare-fun uu___283 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_1c13bd2ec77832e7a9635067d2d081bc))
  :named @kick_partial_app_1c13bd2ec77832e7a9635067d2d081bc))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cright @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_176e4b4c8c36ddca25841a1bb32e75ff))
  :named @kick_partial_app_176e4b4c8c36ddca25841a1bb32e75ff))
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
    :qid @kick_partial_app_64624b6d24efaf3bb9ab4b7c54001bd8))
  :named @kick_partial_app_64624b6d24efaf3bb9ab4b7c54001bd8))


(declare-fun
 Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c
 (Universe Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(228,2-230,43)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c))
  :named refinement_kinding_Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(228,2-230,43)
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
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x5 @x6 @u2 @u3))
      ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(228,2-230,43)
      (forall ((@x10 Term))
       (! (implies
         (HasType @x10 @x5)
         ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(228,2-230,43)
         (=
          (ApplyTT @x1 @x10)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u2 @u3) @x5)
             @x6)
            (FStar.Bijection.bij_comp
             @u2
             @u4
             @u3
             @x5
             @x7
             @x6
             (FStar.Bijection.__proj__Mkcbij__item__bij @u2 @u4 @x5 @x7 @x8)
             (FStar.Bijection.__proj__Mkcbij__item__bij @u4 @u3 @x7 @x6 @x9)))
           @x10)))
        :qid refinement_interpretation_Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c.1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c))
  :named refinement_interpretation_Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c))
; haseq for Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(186,10-186,64); use=FStar.Bijection.fsti(228,2-230,43)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c))
  :named haseqTm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_0d848c2995b90464cfa0c83581e94720))
  :named @kick_partial_app_0d848c2995b90464cfa0c83581e94720))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Bijection.__proj__Mkcbij__item__cleft @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_b460eebc42a6c06d9263307ca5019874))
  :named @kick_partial_app_b460eebc42a6c06d9263307ca5019874))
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
    :qid @kick_partial_app_4cd95115303d64ef3526d6812205bf7b))
  :named @kick_partial_app_4cd95115303d64ef3526d6812205bf7b))



(declare-fun
 Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5
 (Term Term Universe Universe Universe Term Term Term)
 Term)
; typing_Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(229,21-229,44); use=FStar.Bijection.fsti(229,21-229,44)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5 @x0 @x1 @u2 @u3 @u4 @x5 @x6 @x7)
     (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5 @x0 @x1 @u2 @u3 @u4 @x5 @x6 @x7))
    :qid typing_Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5))
  :named typing_Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5))
; interpretation_Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(229,21-229,44); use=FStar.Bijection.fsti(229,21-229,44)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5 @x1 @x2 @u3 @u4 @u5 @x6 @x7 @x8) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u5 @u4) @x6) @x2)
       @x7)
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok @u3 @u5) @x1) @x6)
        @x8)
       @x0)))
    :pattern
     ((ApplyTT (Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5 @x1 @x2 @u3 @u4 @u5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5))
  :named interpretation_Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (ab: a ==~ b) (bc: b ==~ c).
;   (* - Could not prove post-condition *)
;   (forall (x: a). bc.cright (ab.cright x) == (FStar.Bijection.bij_comp ab.bij bc.bij).right x) /\
;   (forall (any_result:
;       cright:
;       (_: a -> c){forall (x: a). cright x == (FStar.Bijection.bij_comp ab.bij bc.bij).right x}).
;       (fun x -> bc.cright (ab.cright x)) == any_result ==>
;       (forall (x: c). ab.cleft (bc.cleft x) == (FStar.Bijection.bij_comp ab.bij bc.bij).left x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cbij_comp’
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
       (HasType @x0 (Tm_type uu___281))
       (HasType @x1 (Tm_type uu___282))
       (HasType @x2 (Tm_type uu___283))
       (HasType @x3 (FStar.Bijection.op_Equals_Equals_Tilde uu___281 uu___282 @x0 @x1))
       (HasType @x4 (FStar.Bijection.op_Equals_Equals_Tilde uu___282 uu___283 @x1 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(228,2-230,43)
      (and
       ;; def=FStar.Bijection.fsti(186,29-186,62); use=FStar.Bijection.fsti(229,21-229,44)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x0)
          ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(229,21-229,44)
          (or
           label_1
           ;; def=FStar.Bijection.fsti(186,39-186,62); use=FStar.Bijection.fsti(229,21-229,44)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok uu___282 uu___283) @x1)
               @x2)
              @x4)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cright@tok uu___281 uu___282) @x0)
                @x1)
               @x3)
              @x5))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok uu___281 uu___283) @x0)
               @x2)
              (FStar.Bijection.bij_comp
               uu___281
               uu___282
               uu___283
               @x0
               @x1
               @x2
               (FStar.Bijection.__proj__Mkcbij__item__bij uu___281 uu___282 @x0 @x1 @x3)
               (FStar.Bijection.__proj__Mkcbij__item__bij uu___282 uu___283 @x1 @x2 @x4)))
             @x5))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(228,2-230,43)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType
            @x5
            (Tm_refine_5bc4a90a6f1f073a32b3feaeb67c4a9c
             uu___281
             uu___283
             uu___282
             @x0
             @x2
             @x1
             @x3
             @x4))
           ;; def=FStar.Bijection.fsti(186,2-229,44); use=FStar.Bijection.fsti(228,2-230,43)
           (=
            (Tm_abs_e3bff4a0a3bc9ee4d200f0718dacf5a5 @x0 @x2 uu___281 uu___283 uu___282 @x1 @x4 @x3)
            @x5))
          ;; def=FStar.Bijection.fsti(187,27-187,58); use=FStar.Bijection.fsti(230,20-230,41)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 @x2)
             ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(230,20-230,41)
             (or
              label_2
              ;; def=FStar.Bijection.fsti(187,37-187,58); use=FStar.Bijection.fsti(230,20-230,41)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok uu___281 uu___282) @x0)
                  @x1)
                 @x3)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Bijection.__proj__Mkcbij__item__cleft@tok uu___282 uu___283) @x1)
                   @x2)
                  @x4)
                 @x6))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.Bijection.__proj__Mkbijection__item__left@tok uu___281 uu___283)
                   @x0)
                  @x2)
                 (FStar.Bijection.bij_comp
                  uu___281
                  uu___282
                  uu___283
                  @x0
                  @x1
                  @x2
                  (FStar.Bijection.__proj__Mkcbij__item__bij uu___281 uu___282 @x0 @x1 @x3)
                  (FStar.Bijection.__proj__Mkcbij__item__bij uu___282 uu___283 @x1 @x2 @x4)))
                @x6))))
            :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.cbij_comp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___98 () Universe)
; universe local constant
(declare-fun uu___99 () Universe)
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
    :qid @kick_partial_app_f2b3e0871bfc1193043e7eb82aece47a))
  :named @kick_partial_app_f2b3e0871bfc1193043e7eb82aece47a))

(declare-fun
 Tm_refine_3077b6ad9f6b190f18dc52ef51224418
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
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
; refinement_interpretation
;;; Fact-ids: 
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
; haseq for Tm_refine_3077b6ad9f6b190f18dc52ef51224418
;;; Fact-ids: 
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
; Encoding query formula : forall (a: Type) (b: Type) (bij: a =~ b).
;   (* - Could not prove post-condition *)
;   forall (_: a) (_: a) (_: Prims.squash (bij.right _ == bij.right _)).
;     (* - Could not prove post-condition *) _ == _
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inj_bij’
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
       (HasType @x0 (Tm_type uu___98))
       (HasType @x1 (Tm_type uu___99))
       (HasType @x2 (FStar.Bijection.op_Equals_Tilde uu___98 uu___99 @x0 @x1)))
      ;; def=FStar.Bijection.fsti(238,4-239,31); use=FStar.Bijection.fsti(238,4-239,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 @x0)
          (HasType @x4 @x0)
          (HasType
           @x5
           (Tm_refine_3077b6ad9f6b190f18dc52ef51224418 uu___99 uu___98 @x0 @x1 @x2 @x3 @x4)))
         ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Bijection.fsti(239,27-239,29)
         (or
          label_1
          ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Bijection.fsti(239,27-239,29)
          (= @x3 @x4)))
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

; QUERY ID: (FStar.Bijection.inj_bij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
    :qid @kick_partial_app_95c53b44c74a4925b28ea02cd836de99))
  :named @kick_partial_app_95c53b44c74a4925b28ea02cd836de99))
(push) ;; push{1
; universe local constant
(declare-fun uu___98 () Universe)
; universe local constant
(declare-fun uu___99 () Universe)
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
    :qid @kick_partial_app_1a6fa3814b46af77ee038cfd8d1b2940))
  :named @kick_partial_app_1a6fa3814b46af77ee038cfd8d1b2940))

(declare-fun
 Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(244,4-245,31)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9))
  :named refinement_kinding_Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(244,4-245,31)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(244,4-245,31)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u3) @x4) @x5)
         @x6)
        @x7)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u2 @u3) @x4) @x5)
         @x6)
        @x8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9))
  :named refinement_interpretation_Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9))
; haseq for Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Bijection.fsti(244,4-245,31)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_7dc43871c6c5ee9730ceb92fc559bec9))
  :named haseqTm_refine_7dc43871c6c5ee9730ceb92fc559bec9))
; Encoding query formula : forall (a: Type) (b: Type) (bij: a =~ b).
;   (* - Could not prove post-condition *)
;   forall (_: b) (_: b) (_: Prims.squash (bij.left _ == bij.left _)).
;     (* - Could not prove post-condition *) _ == _
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inj_bij'’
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
       (HasType @x0 (Tm_type uu___98))
       (HasType @x1 (Tm_type uu___99))
       (HasType @x2 (FStar.Bijection.op_Equals_Tilde uu___98 uu___99 @x0 @x1)))
      ;; def=FStar.Bijection.fsti(244,4-245,31); use=FStar.Bijection.fsti(244,4-245,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 @x1)
          (HasType @x4 @x1)
          (HasType
           @x5
           (Tm_refine_7dc43871c6c5ee9730ceb92fc559bec9 uu___98 uu___99 @x0 @x1 @x2 @x3 @x4)))
         ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Bijection.fsti(245,27-245,29)
         (or
          label_1
          ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Bijection.fsti(245,27-245,29)
          (= @x3 @x4)))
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

; QUERY ID: (FStar.Bijection.inj_bij', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Functions.image_of (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.in_image (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Functions.inverse_of_bij (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.inverse_of_bij@tok (Universe Universe) Term)
(declare-fun FStar.Functions.is_bij (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.is_inverse_of (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Functions.is_surj (Universe Universe Term Term Term) Term)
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
; Constructor
(declare-fun FStar.Injection.injection (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Injection.injection@tok (Universe Universe) Term)
(declare-fun FStar.Injection.inverse (Universe Universe Term Term Term) Term)
(declare-fun FStar.Injection.inverse_f (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Injection.inverse_f@tok (Universe Universe) Term)
(declare-fun FStar.Injection.op_At_Tilde_Greater (Universe Universe Term Term) Term)
(declare-fun FStar.Tactics.Easy.easy (Universe Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_5474e78fb6dd6b5abd2a70c9a4254591 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_96e32a90a3ce038e9e0436a6c2257362 (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_d74eb59ccc664597813572c870b6c41a (Term Universe Term Term) Term)
; x: a -> y: a -> _: Prims.squash (f x == f y) -> Prims.squash (x == y)
(declare-fun Tm_arrow_794eb4df83a869b728182ef72e68a48f (Term Universe Term Universe) Term)
; f: (_: a -> Prims.GTot b) -> Prims.Ghost (_: b -> Prims.GTot a)
(declare-fun Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 (Universe Universe) Term)
; x: image_of i -> y: image_of i -> _: Prims.squash (inverse_f i x == inverse_f i y)   -> Prims.squash (x == y)
(declare-fun Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 (Universe Universe Term Term Term) Term)
; projectee: injection a b -> Prims.GTot (_: a -> Prims.GTot b)
(declare-fun Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 (Universe Universe) Term)
; i: a @~> b -> y: image_of i -> Prims.GTot a
(declare-fun Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe (Universe Universe) Term)
(declare-fun Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_4c7cb397ca5023c3d2a577b85a263348 (Universe Universe Term Term) Term)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
(declare-fun Tm_refine_5ae787da0a1953691b89797af030520c (Universe Term Term Term) Term)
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
; interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u1 @u2))
     (and
      ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fsti(47,20-47,28)
          (Valid
           ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fsti(47,20-47,28)
           (FStar.Functions.is_bij @u1 @u2 @x3 @x4 @x5))
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u1 @u2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u2 @u1 @x4 @x3 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868.1))
      (IsTotFun @x0)
      ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868.2))
      ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u1 @u2)))
    :qid FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868))
  :named FStar.Functions_interpretation_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868))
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
; Equation for FStar.Functions.is_bij
;;; Fact-ids: Name FStar.Functions.is_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(14,4-14,10); use=FStar.Functions.fsti(14,4-14,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4)
     (Prims.l_and
      (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4)
      (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
    :qid defn_equation_FStar.Functions.is_bij))
  :named defn_equation_FStar.Functions.is_bij))
; Equation for FStar.Functions.is_inverse_of
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(24,4-24,17); use=FStar.Functions.fsti(24,4-24,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_d74eb59ccc664597813572c870b6c41a @x2 @u0 @x4 @x5)))
    :pattern ((FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.Functions.is_inverse_of))
  :named defn_equation_FStar.Functions.is_inverse_of))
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
; Equation for FStar.Functions.is_bij
;;; Fact-ids: Name FStar.Functions.is_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(14,4-14,10); use=FStar.Functions.fsti(14,4-14,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
     ;; def=FStar.Functions.fsti(15,2-15,23); use=FStar.Functions.fsti(15,2-15,23)
     (and
      ;; def=FStar.Functions.fsti(15,2-15,10); use=FStar.Functions.fsti(15,2-15,10)
      (Valid
       ;; def=FStar.Functions.fsti(15,2-15,10); use=FStar.Functions.fsti(15,2-15,10)
       (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
      ;; def=FStar.Functions.fsti(15,14-15,23); use=FStar.Functions.fsti(15,14-15,23)
      (Valid
       ;; def=FStar.Functions.fsti(15,14-15,23); use=FStar.Functions.fsti(15,14-15,23)
       (FStar.Functions.is_surj @u0 @u1 @x2 @x3 @x4))))
    :pattern ((FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.is_bij))
  :named equation_FStar.Functions.is_bij))
; Equation for FStar.Functions.is_inverse_of
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(24,4-24,17); use=FStar.Functions.fsti(24,4-24,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.Functions.fsti(25,16-25,28); use=FStar.Functions.fsti(25,16-25,28)
        (= (ApplyTT @x4 (ApplyTT @x5 @x6)) @x6))
       :qid equation_FStar.Functions.is_inverse_of.1)))
    :pattern ((FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Functions.is_inverse_of))
  :named equation_FStar.Functions.is_inverse_of))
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
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,4-45,18); use=FStar.Functions.fsti(45,4-45,18)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Functions.inverse_of_bij@tok @u0 @u1)
     (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u0 @u1))
    :pattern ((FStar.Functions.inverse_of_bij@tok @u0 @u1))
    :qid function_token_typing_FStar.Functions.inverse_of_bij))
  :named function_token_typing_FStar.Functions.inverse_of_bij))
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
; haseq for Tm_refine_0752e98a8041d3bde6eb1d7475f31a97
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(46,11-46,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0752e98a8041d3bde6eb1d7475f31a97))
  :named haseqTm_refine_0752e98a8041d3bde6eb1d7475f31a97))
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
; interpretation_Tm_abs_d74eb59ccc664597813572c870b6c41a
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d74eb59ccc664597813572c870b6c41a @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT @x3 (ApplyTT @x4 @x0)) @x0))
    :pattern ((ApplyTT (Tm_abs_d74eb59ccc664597813572c870b6c41a @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d74eb59ccc664597813572c870b6c41a))
  :named interpretation_Tm_abs_d74eb59ccc664597813572c870b6c41a))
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
; kinding_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(45,36-45,47)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868 @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868))
  :named kinding_Tm_arrow_7f2796a15713cdf7f23c7ec07b50a868))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_d74eb59ccc664597813572c870b6c41a @x1 @u0 @x2 @x3)))
     ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.Functions.fsti(25,16-25,28); use=FStar.Functions.fsti(25,16-25,28)
        (= (ApplyTT @x2 (ApplyTT @x3 @x4)) @x4))
       :qid l_quant_interp_1dfaa4b9a1f6a6f04ba2b7fe146a0efe.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_d74eb59ccc664597813572c870b6c41a @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_1dfaa4b9a1f6a6f04ba2b7fe146a0efe))
  :named l_quant_interp_1dfaa4b9a1f6a6f04ba2b7fe146a0efe))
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
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(46,11-46,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u2 @u3))
      ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fsti(48,28-48,36)
      (Valid
       ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Functions.fsti(48,28-48,36)
       (FStar.Functions.is_bij @u2 @u3 @x4 @x5 @x1))
      ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fsti(48,40-48,59)
      (Valid
       ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Functions.fsti(48,40-48,59)
       (FStar.Functions.is_inverse_of @u3 @u2 @x5 @x4 @x1 @x6))
      ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fsti(48,63-48,82)
      (Valid
       ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Functions.fsti(48,63-48,82)
       (FStar.Functions.is_inverse_of @u2 @u3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
  :named refinement_interpretation_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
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
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,21-45,25); use=FStar.Functions.fsti(46,11-46,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
  :named refinement_kinding_Tm_refine_0752e98a8041d3bde6eb1d7475f31a97))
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
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,4-45,18); use=FStar.Functions.fsti(45,4-45,18)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Functions.fsti(45,4-45,18); use=FStar.Functions.fsti(45,4-45,18)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u0 @u1) @x2) @x3) @x4)
       (FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u0 @u1) @x2) @x3) @x4))
      :pattern ((FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Functions.inverse_of_bij.1))
    :pattern ((FStar.Functions.inverse_of_bij@tok @u0 @u1))
    :qid token_correspondence_FStar.Functions.inverse_of_bij))
  :named token_correspondence_FStar.Functions.inverse_of_bij))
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
;;; Fact-ids: Name FStar.Functions.inverse_of_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(45,4-45,18); use=FStar.Functions.fsti(45,4-45,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fsti(47,20-47,28)
      (Valid
       ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Functions.fsti(47,20-47,28)
       (FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4)
      (Tm_refine_0752e98a8041d3bde6eb1d7475f31a97 @u1 @u0 @x3 @x2 @x4)))
    :pattern ((FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.inverse_of_bij))
  :named typing_FStar.Functions.inverse_of_bij))
; free var typing
;;; Fact-ids: Name FStar.Functions.is_bij; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(14,4-14,10); use=FStar.Functions.fsti(14,4-14,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Functions.is_bij @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.is_bij))
  :named typing_FStar.Functions.is_bij))
; free var typing
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(24,4-24,17); use=FStar.Functions.fsti(24,4-24,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x2 @u1 @u0))
      (HasType @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.Functions.is_inverse_of @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Functions.is_inverse_of))
  :named typing_FStar.Functions.is_inverse_of))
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
; typing_Tm_abs_d74eb59ccc664597813572c870b6c41a
;;; Fact-ids: Name FStar.Functions.is_inverse_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(25,2-25,28); use=FStar.Functions.fsti(25,2-25,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d74eb59ccc664597813572c870b6c41a @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_d74eb59ccc664597813572c870b6c41a @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_d74eb59ccc664597813572c870b6c41a))
  :named typing_Tm_abs_d74eb59ccc664597813572c870b6c41a))
(push) ;; push{1
; universe local constant
(declare-fun uu___235 () Universe)
; universe local constant
(declare-fun uu___236 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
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
    :qid @kick_partial_app_9271e7327df2a30607683b5cb6c461fc))
  :named @kick_partial_app_9271e7327df2a30607683b5cb6c461fc))

; _: a -> Prims.GTot (image_of inj)
(declare-fun Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 (Term Universe Universe Term Term) Term)
; kinding_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(248,14-250,38); use=FStar.Bijection.fsti(250,1-256,3)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 @x0 @u1 @u2 @x3 @x4)
     (Tm_type (U_max @u1 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 @x0 @u1 @u2 @x3 @x4)
       (Tm_type (U_max @u1 @u2))))
    :qid kinding_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52))
  :named kinding_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(248,14-250,38); use=FStar.Bijection.fsti(250,1-256,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Bijection_pre_typing_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52))
  :named FStar.Bijection_pre_typing_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52))
; interpretation_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(248,14-250,38); use=FStar.Bijection.fsti(250,1-256,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 @x1 @u2 @u3 @x4 @x5))
     ;; def=FStar.Bijection.fsti(248,14-250,38); use=FStar.Bijection.fsti(250,1-256,3)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        (HasType (ApplyTT @x0 @x6) (FStar.Injection.image_of @u2 @u3 @x1 @x4 @x5)))
       :pattern ((ApplyTT @x0 @x6))
       :qid FStar.Bijection_interpretation_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52))
  :named FStar.Bijection_interpretation_Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52))
; _: image_of inj -> Prims.GTot a
(declare-fun Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5 (Universe Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(248,14-249,22); use=FStar.Bijection.fsti(249,5-256,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5))
  :named kinding_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(248,14-249,22); use=FStar.Bijection.fsti(249,5-256,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5 @u2 @u3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5 @u2 @u3 @x4 @x5 @x6)))
    :qid FStar.Bijection_pre_typing_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5))
  :named FStar.Bijection_pre_typing_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5))
; interpretation_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(248,14-249,22); use=FStar.Bijection.fsti(249,5-256,3)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5 @u1 @u2 @x3 @x4 @x5))
     ;; def=FStar.Bijection.fsti(248,14-249,22); use=FStar.Bijection.fsti(249,5-256,3)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
        (HasType (ApplyTT @x0 @x6) @x3))
       :pattern ((ApplyTT @x0 @x6))
       :qid FStar.Bijection_interpretation_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5 @u1 @u2 @x3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5))
  :named FStar.Bijection_interpretation_Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u0 @u1) @x2) @x3) @x4))
    :pattern ((FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_e249a078fdb83997286a5be5ddd7bc76))
  :named @kick_partial_app_e249a078fdb83997286a5be5ddd7bc76))

(declare-fun
 Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(250,1-256,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80))
  :named refinement_kinding_Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(250,1-256,3)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(250,1-256,3)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Functions.inverse_of_bij@tok @u2 @u3) @x4)
          (FStar.Injection.image_of @u2 @u3 @x4 @x5 @x6))
         @x7)
        (ApplyTT @x7 @x8))
       @x8)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80))
  :named refinement_interpretation_Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80))
; haseq for Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(250,1-256,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_258a365b44ec576dc1e0f70e5a7cbf80))
  :named haseqTm_refine_258a365b44ec576dc1e0f70e5a7cbf80))
; x: a -> squash (Functions.inverse_of_bij any_result (any_result x) == x)
(declare-fun Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6 (Term Universe Universe Term Term Term) Term)
; kinding_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-248,15); use=FStar.Bijection.fsti(249,5-256,3)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6 @x0 @u1 @u2 @x3 @x4 @x5) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6 @x0 @u1 @u2 @x3 @x4 @x5) (Tm_type @u1)))
    :qid kinding_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6))
  :named kinding_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-248,15); use=FStar.Bijection.fsti(249,5-256,3)
  (forall
    ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6 @x2 @u3 @u4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6 @x2 @u3 @u4 @x5 @x6 @x7)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6))
  :named FStar.Bijection_pre_typing_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6))
; interpretation_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-248,15); use=FStar.Bijection.fsti(249,5-256,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6 @x1 @u2 @u3 @x4 @x5 @x6))
     (and
      ;; def=FStar.Bijection.fsti(25,22-248,15); use=FStar.Bijection.fsti(249,5-256,3)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x1)
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_refine_258a365b44ec576dc1e0f70e5a7cbf80 @u2 @u3 @x1 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Bijection_interpretation_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6 @x1 @u2 @u3 @x4 @x5 @x6)))
    :qid FStar.Bijection_interpretation_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6))
  :named FStar.Bijection_interpretation_Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6))



(declare-fun Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c (Term Universe Universe Term Term) Term)
; typing_Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(250,51-250,58); use=FStar.Bijection.fsti(250,51-250,58)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c @x0 @u1 @u2 @x3 @x4)
     (Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 @x0 @u1 @u2 @x3 @x4))
    :pattern ((Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c))
  :named typing_Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c))
; interpretation_Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(250,51-250,58); use=FStar.Bijection.fsti(250,51-250,58)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c @x1 @u2 @u3 @x4 @x5) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u3) @x1) @x4)
       @x5)
      @x0))
    :pattern ((ApplyTT (Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c))
  :named interpretation_Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c))
; Encoding query formula : forall (a: Type) (b: Type) (inj: a @~> b).
;   (* - Could not prove post-condition *)
;   (forall (x: a).
;       (* - Could not prove post-condition *)
;       forall (any_result: b). inj.f x == any_result ==> FStar.Functions.in_image inj.f (inj.f x)) /\
;   (forall (any_result: (_: a -> Prims.GTot (FStar.Injection.image_of inj))).
;       (fun x -> inj.f x) == any_result ==>
;       FStar.Functions.is_bij any_result /\
;       (forall (pure_result: (_: FStar.Injection.image_of inj -> Prims.GTot a)).
;           FStar.Functions.is_bij pure_result /\ FStar.Functions.is_inverse_of pure_result any_result /\
;           FStar.Functions.is_inverse_of any_result pure_result ==>
;           FStar.Functions.inverse_of_bij any_result == pure_result ==>
;           (forall (_: a).
;               (* - Could not prove post-condition *)
;               FStar.Functions.inverse_of_bij any_result (any_result _) == _) /\
;           (forall (any_result:
;               (x: a -> Prims.squash (FStar.Functions.inverse_of_bij any_result (any_result x) == x)))
;               (_: FStar.Injection.image_of inj).
;               (* - Could not prove post-condition *)
;               any_result (FStar.Functions.inverse_of_bij any_result _) == _)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_inj’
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
       (HasType @x0 (Tm_type uu___235))
       (HasType @x1 (Tm_type uu___236))
       (HasType @x2 (FStar.Injection.op_At_Tilde_Greater uu___235 uu___236 @x0 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(250,1-256,3)
      (and
       ;; def=FStar.Bijection.fsti(250,1-256,3); use=FStar.Bijection.fsti(250,1-256,3)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 @x0)
          ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(250,51-250,58)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 @x1)
              ;; def=FStar.Bijection.fsti(250,24-250,58); use=FStar.Bijection.fsti(250,51-250,58)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___235 uu___236) @x0)
                  @x1)
                 @x2)
                @x3)
               @x4))
             ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Bijection.fsti(250,51-250,58)
             (or
              label_1
              ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Bijection.fsti(250,51-250,58)
              (Valid
               ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Bijection.fsti(250,51-250,58)
               (FStar.Functions.in_image
                uu___235
                uu___236
                @x0
                @x1
                (FStar.Injection.__proj__Mkinjection__item__f uu___235 uu___236 @x0 @x1 @x2)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___235 uu___236) @x0)
                   @x1)
                  @x2)
                 @x3)))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(250,1-256,3)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType
            @x3
            (Tm_ghost_arrow_bbfdab98379a4558759abefdc1acfa52 @x0 uu___235 uu___236 @x1 @x2))
           ;; def=FStar.Bijection.fsti(250,6-250,58); use=FStar.Bijection.fsti(250,6-250,58)
           (= (Tm_abs_1ca41f99c524fd07ca16d076d72e1f8c @x0 uu___235 uu___236 @x1 @x2) @x3))
          ;; def=Prims.fst(409,29-409,97); use=FStar.Bijection.fsti(250,1-256,3)
          (and
           ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Bijection.fsti(250,1-256,3)
           (or
            label_2
            ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Bijection.fsti(250,1-256,3)
            (Valid
             ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Bijection.fsti(250,1-256,3)
             (FStar.Functions.is_bij
              uu___235
              uu___236
              @x0
              (FStar.Injection.image_of uu___235 uu___236 @x0 @x1 @x2)
              @x3)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fsti(250,1-256,3)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType
                @x4
                (Tm_ghost_arrow_103c5ea6236ff1fec003df1dc25c56e5 uu___235 uu___236 @x0 @x1 @x2))
               ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Bijection.fsti(250,1-256,3)
               (Valid
                ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Bijection.fsti(250,1-256,3)
                (FStar.Functions.is_bij
                 uu___236
                 uu___235
                 (FStar.Injection.image_of uu___235 uu___236 @x0 @x1 @x2)
                 @x0
                 @x4))
               ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Bijection.fsti(250,1-256,3)
               (Valid
                ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Bijection.fsti(250,1-256,3)
                (FStar.Functions.is_inverse_of
                 uu___235
                 uu___236
                 @x0
                 (FStar.Injection.image_of uu___235 uu___236 @x0 @x1 @x2)
                 @x4
                 @x3))
               ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Bijection.fsti(250,1-256,3)
               (Valid
                ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Bijection.fsti(250,1-256,3)
                (FStar.Functions.is_inverse_of
                 uu___236
                 uu___235
                 (FStar.Injection.image_of uu___235 uu___236 @x0 @x1 @x2)
                 @x0
                 @x3
                 @x4))
               ;; def=FStar.Bijection.fsti(20,2-253,47); use=FStar.Bijection.fsti(250,1-256,3)
               (=
                (FStar.Functions.inverse_of_bij
                 uu___235
                 uu___236
                 @x0
                 (FStar.Injection.image_of uu___235 uu___236 @x0 @x1 @x2)
                 @x3)
                @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(250,1-256,3)
              (and
               ;; def=FStar.Bijection.fsti(250,1-256,3); use=FStar.Bijection.fsti(250,1-256,3)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 @x0)
                  ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(255,27-255,29)
                  (or
                   label_3
                   ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(255,27-255,29)
                   (=
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT (FStar.Functions.inverse_of_bij@tok uu___235 uu___236) @x0)
                       (FStar.Injection.image_of uu___235 uu___236 @x0 @x1 @x2))
                      @x3)
                     (ApplyTT @x3 @x5))
                    @x5)))
                 :qid @query.5))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(250,1-256,3)
               (forall ((@x5 Term))
                (! (implies
                  (HasType
                   @x5
                   (Tm_arrow_09b9e1e25f42f711feb311a6e6c910c6 @x0 uu___235 uu___236 @x1 @x2 @x3))
                  ;; def=FStar.Bijection.fsti(250,1-256,3); use=FStar.Bijection.fsti(250,1-256,3)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 (FStar.Injection.image_of uu___235 uu___236 @x0 @x1 @x2))
                     ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(254,27-254,29)
                     (or
                      label_4
                      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(254,27-254,29)
                      (=
                       (ApplyTT
                        @x3
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT (FStar.Functions.inverse_of_bij@tok uu___235 uu___236) @x0)
                           (FStar.Injection.image_of uu___235 uu___236 @x0 @x1 @x2))
                          @x3)
                         @x6))
                       @x6)))
                    :qid @query.7)))
                 :qid @query.6))))
             :qid @query.4))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.bij_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
    :qid @kick_partial_app_bbc1b1b711d134c7d66e35f927b5bc3a))
  :named @kick_partial_app_bbc1b1b711d134c7d66e35f927b5bc3a))
(push) ;; push{1
; universe local constant
(declare-fun uu___233 () Universe)
; universe local constant
(declare-fun uu___234 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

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
    :qid @kick_partial_app_04140e12625e112b08a7d18836a472a7))
  :named @kick_partial_app_04140e12625e112b08a7d18836a472a7))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u0 @u1) @x2) @x3) @x4))
    :pattern ((FStar.Functions.inverse_of_bij @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_1cd73f42e527f89492d222735bd0df83))
  :named @kick_partial_app_1cd73f42e527f89492d222735bd0df83))


(declare-fun Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae))
  :named refinement_kinding_Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(263,2-266,29)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u2 @u3) @x4) @x5)
         (FStar.Injection.__proj__Mkinjection__item__f @u2 @u3 @x4 @x5 @x6))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u3) @x4) @x5)
          @x6)
         @x7))
       @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae))
  :named refinement_interpretation_Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae))
; haseq for Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_3386df71f1f5ac4fcc0576a093f3b0ae))
  :named haseqTm_refine_3386df71f1f5ac4fcc0576a093f3b0ae))
; x: a -> squash (Functions.inverse_of_bij inj.f (inj.f x) == x)
(declare-fun Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221 (Term Universe Universe Term Term) Term)
; kinding_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-258,16); use=FStar.Bijection.fsti(259,11-266,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221 @x0 @u1 @u2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221 @x0 @u1 @u2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221))
  :named kinding_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-258,16); use=FStar.Bijection.fsti(259,11-266,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221 @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221 @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221))
  :named FStar.Bijection_pre_typing_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221))
; interpretation_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-258,16); use=FStar.Bijection.fsti(259,11-266,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221 @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Bijection.fsti(25,22-258,16); use=FStar.Bijection.fsti(259,11-266,29)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_3386df71f1f5ac4fcc0576a093f3b0ae @u2 @u3 @x1 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Bijection_interpretation_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221 @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221))
  :named FStar.Bijection_interpretation_Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221))




(declare-fun Tm_refine_30b14c3c8e90ba1eee671c1092500ec3 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_30b14c3c8e90ba1eee671c1092500ec3 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_30b14c3c8e90ba1eee671c1092500ec3 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_30b14c3c8e90ba1eee671c1092500ec3))
  :named refinement_kinding_Tm_refine_30b14c3c8e90ba1eee671c1092500ec3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_30b14c3c8e90ba1eee671c1092500ec3 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(263,2-266,29)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u3 @u2) @x4) @x5)
         @x6)
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Functions.inverse_of_bij@tok @u3 @u2) @x4) @x5)
          (FStar.Injection.__proj__Mkinjection__item__f @u3 @u2 @x4 @x5 @x6))
         @x7))
       @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_30b14c3c8e90ba1eee671c1092500ec3 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_30b14c3c8e90ba1eee671c1092500ec3))
  :named refinement_interpretation_Tm_refine_30b14c3c8e90ba1eee671c1092500ec3))
; haseq for Tm_refine_30b14c3c8e90ba1eee671c1092500ec3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_30b14c3c8e90ba1eee671c1092500ec3 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_30b14c3c8e90ba1eee671c1092500ec3 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_30b14c3c8e90ba1eee671c1092500ec3))
  :named haseqTm_refine_30b14c3c8e90ba1eee671c1092500ec3))
; y: b -> squash (inj.f (Functions.inverse_of_bij inj.f y) == y)
(declare-fun Tm_arrow_b848598d8d4bd593b32713c109da2e1c (Term Universe Universe Term Term) Term)
; kinding_Tm_arrow_b848598d8d4bd593b32713c109da2e1c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,22-258,19); use=FStar.Bijection.fsti(259,16-266,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_b848598d8d4bd593b32713c109da2e1c @x0 @u1 @u2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_b848598d8d4bd593b32713c109da2e1c @x0 @u1 @u2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_b848598d8d4bd593b32713c109da2e1c))
  :named kinding_Tm_arrow_b848598d8d4bd593b32713c109da2e1c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,22-258,19); use=FStar.Bijection.fsti(259,16-266,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b848598d8d4bd593b32713c109da2e1c @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b848598d8d4bd593b32713c109da2e1c @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_b848598d8d4bd593b32713c109da2e1c))
  :named FStar.Bijection_pre_typing_Tm_arrow_b848598d8d4bd593b32713c109da2e1c))
; interpretation_Tm_arrow_b848598d8d4bd593b32713c109da2e1c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,22-258,19); use=FStar.Bijection.fsti(259,16-266,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b848598d8d4bd593b32713c109da2e1c @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Bijection.fsti(26,22-258,19); use=FStar.Bijection.fsti(259,16-266,29)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_30b14c3c8e90ba1eee671c1092500ec3 @u2 @u3 @x4 @x1 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Bijection_interpretation_Tm_arrow_b848598d8d4bd593b32713c109da2e1c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b848598d8d4bd593b32713c109da2e1c @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_arrow_b848598d8d4bd593b32713c109da2e1c))
  :named FStar.Bijection_interpretation_Tm_arrow_b848598d8d4bd593b32713c109da2e1c))
(declare-fun Tm_refine_a3fa32441ae13e04cb6459bbda28a24d (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_a3fa32441ae13e04cb6459bbda28a24d @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a3fa32441ae13e04cb6459bbda28a24d @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a3fa32441ae13e04cb6459bbda28a24d))
  :named refinement_kinding_Tm_refine_a3fa32441ae13e04cb6459bbda28a24d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a3fa32441ae13e04cb6459bbda28a24d @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(263,2-266,29)
      (=
       (ApplyTT
        (FStar.Functions.inverse_of_bij
         @u2
         @u3
         @x4
         @x5
         (FStar.Injection.__proj__Mkinjection__item__f @u2 @u3 @x4 @x5 @x6))
        (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f @u2 @u3 @x4 @x5 @x6) @x7))
       @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a3fa32441ae13e04cb6459bbda28a24d @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_a3fa32441ae13e04cb6459bbda28a24d))
  :named refinement_interpretation_Tm_refine_a3fa32441ae13e04cb6459bbda28a24d))
; haseq for Tm_refine_a3fa32441ae13e04cb6459bbda28a24d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_a3fa32441ae13e04cb6459bbda28a24d @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_a3fa32441ae13e04cb6459bbda28a24d @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_a3fa32441ae13e04cb6459bbda28a24d))
  :named haseqTm_refine_a3fa32441ae13e04cb6459bbda28a24d))
; _: a -> squash (Functions.inverse_of_bij inj.f (inj.f _) == _)
(declare-fun Tm_arrow_69c23780744d992241442ab6470051b7 (Term Universe Universe Term Term) Term)
; kinding_Tm_arrow_69c23780744d992241442ab6470051b7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-258,16); use=FStar.Bijection.fsti(259,11-266,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_69c23780744d992241442ab6470051b7 @x0 @u1 @u2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_69c23780744d992241442ab6470051b7 @x0 @u1 @u2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_69c23780744d992241442ab6470051b7))
  :named kinding_Tm_arrow_69c23780744d992241442ab6470051b7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-258,16); use=FStar.Bijection.fsti(259,11-266,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_69c23780744d992241442ab6470051b7 @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_69c23780744d992241442ab6470051b7 @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_69c23780744d992241442ab6470051b7))
  :named FStar.Bijection_pre_typing_Tm_arrow_69c23780744d992241442ab6470051b7))
; interpretation_Tm_arrow_69c23780744d992241442ab6470051b7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(25,22-258,16); use=FStar.Bijection.fsti(259,11-266,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_69c23780744d992241442ab6470051b7 @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Bijection.fsti(25,22-258,16); use=FStar.Bijection.fsti(259,11-266,29)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_a3fa32441ae13e04cb6459bbda28a24d @u2 @u3 @x1 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Bijection_interpretation_Tm_arrow_69c23780744d992241442ab6470051b7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_69c23780744d992241442ab6470051b7 @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_arrow_69c23780744d992241442ab6470051b7))
  :named FStar.Bijection_interpretation_Tm_arrow_69c23780744d992241442ab6470051b7))
(declare-fun Tm_abs_b45eac311b26bfc2184c014a25d418c1 (Term Universe Universe Term Term) Term)
; typing_Tm_abs_b45eac311b26bfc2184c014a25d418c1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(266,25-266,27); use=FStar.Bijection.fsti(266,25-266,27)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_b45eac311b26bfc2184c014a25d418c1 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_69c23780744d992241442ab6470051b7 @x0 @u1 @u2 @x3 @x4))
    :pattern ((Tm_abs_b45eac311b26bfc2184c014a25d418c1 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_b45eac311b26bfc2184c014a25d418c1))
  :named typing_Tm_abs_b45eac311b26bfc2184c014a25d418c1))
; interpretation_Tm_abs_b45eac311b26bfc2184c014a25d418c1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(266,25-266,27); use=FStar.Bijection.fsti(266,25-266,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (= (ApplyTT (Tm_abs_b45eac311b26bfc2184c014a25d418c1 @x1 @u2 @u3 @x4 @x5) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_b45eac311b26bfc2184c014a25d418c1 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_b45eac311b26bfc2184c014a25d418c1))
  :named interpretation_Tm_abs_b45eac311b26bfc2184c014a25d418c1))
(declare-fun Tm_refine_506a3f242a783109ab63a9d524149ffd (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_506a3f242a783109ab63a9d524149ffd @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_506a3f242a783109ab63a9d524149ffd @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_506a3f242a783109ab63a9d524149ffd))
  :named refinement_kinding_Tm_refine_506a3f242a783109ab63a9d524149ffd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_506a3f242a783109ab63a9d524149ffd @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(263,2-266,29)
      (=
       (ApplyTT
        (FStar.Injection.__proj__Mkinjection__item__f @u3 @u2 @x4 @x5 @x6)
        (ApplyTT
         (FStar.Functions.inverse_of_bij
          @u3
          @u2
          @x4
          @x5
          (FStar.Injection.__proj__Mkinjection__item__f @u3 @u2 @x4 @x5 @x6))
         @x7))
       @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_506a3f242a783109ab63a9d524149ffd @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_506a3f242a783109ab63a9d524149ffd))
  :named refinement_interpretation_Tm_refine_506a3f242a783109ab63a9d524149ffd))
; haseq for Tm_refine_506a3f242a783109ab63a9d524149ffd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(263,2-266,29)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_506a3f242a783109ab63a9d524149ffd @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_506a3f242a783109ab63a9d524149ffd @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_506a3f242a783109ab63a9d524149ffd))
  :named haseqTm_refine_506a3f242a783109ab63a9d524149ffd))
; _: b -> squash (inj.f (Functions.inverse_of_bij inj.f _) == _)
(declare-fun Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0 (Term Universe Universe Term Term) Term)
; kinding_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,22-258,19); use=FStar.Bijection.fsti(259,16-266,29)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0 @x0 @u1 @u2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0 @x0 @u1 @u2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0))
  :named kinding_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,22-258,19); use=FStar.Bijection.fsti(259,16-266,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0 @x2 @u3 @u4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0 @x2 @u3 @u4 @x5 @x6)))
    :qid FStar.Bijection_pre_typing_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0))
  :named FStar.Bijection_pre_typing_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0))
; interpretation_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(26,22-258,19); use=FStar.Bijection.fsti(259,16-266,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0 @x1 @u2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Bijection.fsti(26,22-258,19); use=FStar.Bijection.fsti(259,16-266,29)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_506a3f242a783109ab63a9d524149ffd @u2 @u3 @x4 @x1 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Bijection_interpretation_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0 @x1 @u2 @u3 @x4 @x5)))
    :qid FStar.Bijection_interpretation_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0))
  :named FStar.Bijection_interpretation_Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0))
(declare-fun Tm_abs_71d61a032edcd8efe3a23367532e5e02 (Term Universe Universe Term Term) Term)
; typing_Tm_abs_71d61a032edcd8efe3a23367532e5e02
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(265,25-265,27); use=FStar.Bijection.fsti(265,25-265,27)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_71d61a032edcd8efe3a23367532e5e02 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_811fa0bf8c0d4d921acd42afb37f0ef0 @x0 @u1 @u2 @x3 @x4))
    :pattern ((Tm_abs_71d61a032edcd8efe3a23367532e5e02 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_71d61a032edcd8efe3a23367532e5e02))
  :named typing_Tm_abs_71d61a032edcd8efe3a23367532e5e02))
; interpretation_Tm_abs_71d61a032edcd8efe3a23367532e5e02
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Bijection.fsti(265,25-265,27); use=FStar.Bijection.fsti(265,25-265,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (= (ApplyTT (Tm_abs_71d61a032edcd8efe3a23367532e5e02 @x1 @u2 @u3 @x4 @x5) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_71d61a032edcd8efe3a23367532e5e02 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_71d61a032edcd8efe3a23367532e5e02))
  :named interpretation_Tm_abs_71d61a032edcd8efe3a23367532e5e02))
; Encoding query formula : forall (a: Type) (b: Type) (inj: a @~> b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (a =~ b)).
;     FStar.Functions.is_surj inj.f /\ (forall (pure_result: a =~ b). p pure_result) ==>
;     FStar.Functions.is_bij inj.f /\
;     (forall (pure_result: (_: b -> Prims.GTot a)).
;         FStar.Functions.is_bij pure_result /\ FStar.Functions.is_inverse_of pure_result inj.f /\
;         FStar.Functions.is_inverse_of inj.f pure_result ==>
;         FStar.Functions.inverse_of_bij inj.f == pure_result ==>
;         (forall (_: a).
;             (* - Could not prove post-condition *)
;             FStar.Functions.inverse_of_bij inj.f (inj.f _) == _) /\
;         (forall (any_result:
;             (x: a -> Prims.squash (FStar.Functions.inverse_of_bij inj.f (inj.f x) == x))).
;             (forall (_: b).
;                 (* - Could not prove post-condition *)
;                 inj.f (FStar.Functions.inverse_of_bij inj.f _) == _) /\
;             (forall (any_result:
;                 (y: b -> Prims.squash (inj.f (FStar.Functions.inverse_of_bij inj.f y) == y)))
;                 (any_result: FStar.Bijection.bijection a b).
;                 any_result ==
;                 FStar.Bijection.Mkbijection inj.f
;                   (FStar.Functions.inverse_of_bij inj.f)
;                   (fun _ -> ())
;                   (fun _ -> ()) ==>
;                 (forall (return_val: a =~ b). return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bij_inj'’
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
       (HasType @x0 (Tm_type uu___233))
       (HasType @x1 (Tm_type uu___234))
       (HasType @x2 (FStar.Injection.op_At_Tilde_Greater uu___233 uu___234 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (Prims.pure_post
            (U_max uu___233 uu___234)
            (FStar.Bijection.op_Equals_Tilde uu___233 uu___234 @x0 @x1)))
          ;; def=FStar.Bijection.fsti(260,20-260,43); use=FStar.Bijection.fsti(263,2-266,29)
          (Valid
           ;; def=FStar.Bijection.fsti(260,20-260,43); use=FStar.Bijection.fsti(263,2-266,29)
           (FStar.Functions.is_surj
            uu___233
            uu___234
            @x0
            @x1
            (FStar.Injection.__proj__Mkinjection__item__f uu___233 uu___234 @x0 @x1 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fsti(263,2-266,29)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 (FStar.Bijection.op_Equals_Tilde uu___233 uu___234 @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fsti(263,2-266,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fsti(263,2-266,29)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fsti(263,2-266,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Bijection.fsti(263,2-266,29)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Bijection.fsti(263,2-266,29)
         (and
          ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Bijection.fsti(263,2-266,29)
          (or
           label_2
           ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Bijection.fsti(263,2-266,29)
           (Valid
            ;; def=FStar.Functions.fsti(47,20-47,28); use=FStar.Bijection.fsti(263,2-266,29)
            (FStar.Functions.is_bij
             uu___233
             uu___234
             @x0
             @x1
             (FStar.Injection.__proj__Mkinjection__item__f uu___233 uu___234 @x0 @x1 @x2))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Bijection.fsti(263,2-266,29)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType
               @x4
               (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x0 uu___234 uu___233))
              ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Bijection.fsti(263,2-266,29)
              (Valid
               ;; def=FStar.Functions.fsti(48,28-48,36); use=FStar.Bijection.fsti(263,2-266,29)
               (FStar.Functions.is_bij uu___234 uu___233 @x1 @x0 @x4))
              ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Bijection.fsti(263,2-266,29)
              (Valid
               ;; def=FStar.Functions.fsti(48,40-48,59); use=FStar.Bijection.fsti(263,2-266,29)
               (FStar.Functions.is_inverse_of
                uu___233
                uu___234
                @x0
                @x1
                @x4
                (FStar.Injection.__proj__Mkinjection__item__f uu___233 uu___234 @x0 @x1 @x2)))
              ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Bijection.fsti(263,2-266,29)
              (Valid
               ;; def=FStar.Functions.fsti(48,63-48,82); use=FStar.Bijection.fsti(263,2-266,29)
               (FStar.Functions.is_inverse_of
                uu___234
                uu___233
                @x1
                @x0
                (FStar.Injection.__proj__Mkinjection__item__f uu___233 uu___234 @x0 @x1 @x2)
                @x4))
              ;; def=FStar.Bijection.fsti(20,2-264,45); use=FStar.Bijection.fsti(263,2-266,29)
              (=
               (FStar.Functions.inverse_of_bij
                uu___233
                uu___234
                @x0
                @x1
                (FStar.Injection.__proj__Mkinjection__item__f uu___233 uu___234 @x0 @x1 @x2))
               @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(263,2-266,29)
             (and
              ;; def=FStar.Bijection.fsti(263,2-266,29); use=FStar.Bijection.fsti(263,2-266,29)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(266,25-266,27)
                 (or
                  label_3
                  ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(266,25-266,27)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.Functions.inverse_of_bij@tok uu___233 uu___234) @x0)
                      @x1)
                     (FStar.Injection.__proj__Mkinjection__item__f uu___233 uu___234 @x0 @x1 @x2))
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Injection.__proj__Mkinjection__item__f@tok uu___233 uu___234)
                        @x0)
                       @x1)
                      @x2)
                     @x5))
                   @x5)))
                :qid @query.4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(263,2-266,29)
              (forall ((@x5 Term))
               (! (implies
                 (HasType
                  @x5
                  (Tm_arrow_70a322e1d8a51f98083ee7f9fe7fd221 @x0 uu___233 uu___234 @x1 @x2))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(263,2-266,29)
                 (and
                  ;; def=FStar.Bijection.fsti(263,2-266,29); use=FStar.Bijection.fsti(263,2-266,29)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 @x1)
                     ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(265,25-265,27)
                     (or
                      label_4
                      ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(265,25-265,27)
                      (=
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Injection.__proj__Mkinjection__item__f@tok uu___233 uu___234)
                           @x0)
                          @x1)
                         @x2)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT (FStar.Functions.inverse_of_bij@tok uu___233 uu___234) @x0)
                           @x1)
                          (FStar.Injection.__proj__Mkinjection__item__f
                           uu___233
                           uu___234
                           @x0
                           @x1
                           @x2))
                         @x6))
                       @x6)))
                    :qid @query.6))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(263,2-266,29)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType
                      @x6
                      (Tm_arrow_b848598d8d4bd593b32713c109da2e1c @x1 uu___234 uu___233 @x0 @x2))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(263,2-266,29)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (FStar.Bijection.bijection uu___233 uu___234 @x0 @x1))
                         ;; def=FStar.Bijection.fsti(259,10-266,29); use=FStar.Bijection.fsti(263,2-266,29)
                         (=
                          @x7
                          (FStar.Bijection.Mkbijection
                           uu___233
                           uu___234
                           @x0
                           @x1
                           (FStar.Injection.__proj__Mkinjection__item__f
                            uu___233
                            uu___234
                            @x0
                            @x1
                            @x2)
                           (FStar.Functions.inverse_of_bij
                            uu___233
                            uu___234
                            @x0
                            @x1
                            (FStar.Injection.__proj__Mkinjection__item__f
                             uu___233
                             uu___234
                             @x0
                             @x1
                             @x2))
                           (Tm_abs_b45eac311b26bfc2184c014a25d418c1 @x0 uu___233 uu___234 @x1 @x2)
                           (Tm_abs_71d61a032edcd8efe3a23367532e5e02 @x1 uu___234 uu___233 @x0 @x2))))
                        ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (FStar.Bijection.op_Equals_Tilde uu___233 uu___234 @x0 @x1))
                            ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                            (= @x8 @x7))
                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                           (Valid
                            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                            (ApplyTT @x3 @x8)))
                          :qid @query.9)))
                       :qid @query.8)))
                    :qid @query.7))))
                :qid @query.5))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Bijection.bij_inj', 1)
; STATUS: unsat
